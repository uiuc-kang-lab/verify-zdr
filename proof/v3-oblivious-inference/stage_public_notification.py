"""Give both trusted client roles one compiled notification thread and timer path."""
from pathlib import Path
import shutil


def install(dest, replace):
    bins = dest/"tee/nitro/src/bin"
    roles = [bins/"client_checkpoint",bins/"genuine_checkpoint"]
    public = bins/"public_notification"
    public.mkdir()
    controls = dest/"tee/nitro/examples/check_public_notification"
    controls.mkdir()
    shutil.copyfile(Path(__file__).with_name("public_notification_controls.rs"),controls/"main.rs")
    for name in ("atomic_release_slot.rs","timerfd.rs","dispatcher.rs"):
        src = roles[0]/name
        if src.read_bytes() != (roles[1]/name).read_bytes():
            raise ValueError(f"role-specific release implementation in {name}")
        shutil.copyfile(src,public/name)
    for name in ("timerfd.rs","dispatcher.rs"):
        path = public/name
        path.write_text(path.read_text().replace("pub(super)", "pub(crate)"))
    with (public/"dispatcher.rs").open("a") as output:
        output.write("""
#[inline(never)]
pub(crate) fn start<'scope,'env>(
    scope:&'scope std::thread::Scope<'scope,'env>, dispatcher:&'scope Dispatcher,
    timer:Armed, observer:&'scope UnixDatagram,
)->io::Result<std::thread::ScopedJoinHandle<'scope,io::Result<()>>> {
    std::thread::Builder::new().spawn_scoped(scope, move || dispatcher.dispatch(timer,observer))
}
""")
    clock = None
    for role in roles:
        path = role/"mod.rs"
        source = path.read_text()
        snippet = source[source.index("fn monotonic_ns()"):source.index("pub fn request")]
        if clock is not None and clock != snippet:
            raise ValueError("role clocks differ")
        clock = snippet
        replace(path,snippet,"use crate::public_notification::{dispatcher, monotonic_ns, timerfd};\n\n")
        replace(path,"mod dispatcher;\nmod timerfd;\n","")
        replace(path,"let public= &dispatcher;\n        let release=thread::Builder::new().spawn_scoped(scope,move || public.dispatch(timer,observer))?;",
                "let release = dispatcher::start(scope, &dispatcher, timer, observer)?;")
    (public/"mod.rs").write_text("use std::io;\npub(crate) mod dispatcher;\npub(crate) mod timerfd;\n"
                                 + "pub(crate) " + clock)
    replace(bins/"client.rs","mod genuine_checkpoint;","mod genuine_checkpoint;\nmod public_notification;")


def place(dest, replace):
    public = dest/"tee/nitro/src/bin/public_notification"
    shutil.copyfile(Path(__file__).with_name("public_notification_affinity.rs"),public/"affinity.rs")
    with (public/"mod.rs").open("a") as output:
        output.write("\nmod affinity;\n")
    replace(public/"dispatcher.rs",
            "    std::thread::Builder::new().spawn_scoped(scope, move || dispatcher.dispatch(timer,observer))",
            """    let cpu = super::affinity::target()?;
    std::thread::Builder::new().name("v3-notify".into()).spawn_scoped(scope, move || {
        super::affinity::bind(cpu)?;
        dispatcher.dispatch(timer,observer)
    })""")


def isolate_latch(dest, replace, *, stack=False):
    public = dest/"tee/nitro/src/bin/public_notification"
    replace(public/"atomic_release_slot.rs", "pub(super) struct ReleaseSlot(AtomicU8);",
            """#[repr(C, align(64))]
pub(super) struct ReleaseSlot(AtomicU8);

const _: () = {
    assert!(std::mem::align_of::<ReleaseSlot>() == 64);
    assert!(std::mem::size_of::<ReleaseSlot>() == 64);
};""")
    if stack:
        use_common_stack_slot(dest, replace)
        return
    replace(public/"dispatcher.rs", "bit:slot::ReleaseSlot,", "bit:Box<slot::ReleaseSlot>,")
    replace(public/"dispatcher.rs", "bit:slot::ReleaseSlot::new()",
            "bit:Box::new(slot::ReleaseSlot::new())")


def use_common_stack_slot(dest, replace):
    bins = dest/"tee/nitro/src/bin"
    public = bins/"public_notification"
    slot = public/"atomic_release_slot.rs"
    replace(slot, "pub(super) struct ReleaseSlot", "pub(crate) struct ReleaseSlot")
    replace(slot, "pub(super) fn new()", "pub(crate) fn new()")
    dispatcher = public/"dispatcher.rs"
    replace(dispatcher, 'mod slot;', 'mod slot;\npub(crate) use slot::ReleaseSlot;')
    replace(dispatcher, 'struct Dispatcher {', "struct Dispatcher<'a> {")
    replace(dispatcher, 'bit:slot::ReleaseSlot,', "bit:&'a ReleaseSlot,")
    replace(dispatcher, 'impl Dispatcher {', "impl<'a> Dispatcher<'a> {")
    replace(dispatcher, 'fn new(cutoff:u64)', "fn new(cutoff:u64, bit:&'a ReleaseSlot)")
    replace(dispatcher, 'Self{target,bit:slot::ReleaseSlot::new()}', 'Self{target,bit}')
    replace(dispatcher, "dispatcher:&'scope Dispatcher,", "dispatcher:&'scope Dispatcher<'scope>,")
    for role in ("genuine_checkpoint", "client_checkpoint"):
        path = bins/role/"mod.rs"
        replace(path, "fn request<T: Send>(receive:", "fn request<T: Send>(bit:&dispatcher::ReleaseSlot, receive:")
        replace(path, "run(deadline, &observer,", "run(deadline, &observer, bit,")
        replace(path, "fn run<T: Send>(deadline: u64, observer: &UnixDatagram,",
                "fn run<T: Send>(deadline: u64, observer: &UnixDatagram, bit:&dispatcher::ReleaseSlot,")
        replace(path, "Dispatcher::new(deadline)?", "Dispatcher::new(deadline,bit)?")
    client = bins/"client.rs"
    replace(client, '    match std::env::var("V3_TRUSTED_CLIENT_ROLE")',
            '    let bit = public_notification::dispatcher::ReleaseSlot::new();\n'
            '    match std::env::var("V3_TRUSTED_CLIENT_ROLE")')
    for role, checkpoint in (("genuine_request","genuine_checkpoint"), ("cover_request","client_checkpoint")):
        replace(client, f"fn {role}(mut stream:", f"fn {role}(bit:&public_notification::dispatcher::ReleaseSlot, mut stream:")
        replace(client, f"{checkpoint}::request(move", f"{checkpoint}::request(bit, move")
        replace(client, f"{role}(stream, session, release)", f"{role}(&bit, stream, session, release)")
    example = dest/"tee/nitro/examples/check_public_notification/main.rs"
    replace(example, "let (dispatcher, timer) = Dispatcher::new(cutoff)?;",
            "let slot = public_notification::dispatcher::ReleaseSlot::new();\n"
            "    let (dispatcher, timer) = Dispatcher::new(cutoff,&slot)?;")
