"""Stage a distinct x86 development profile over the existing padded channel."""
from pathlib import Path
import argparse
import os
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"unexpected V3 integration point in {path}: {old}")
    path.write_text(text.replace(old, new))


def stage(dest, integer_divider=False, timed_request=False, timed_response=False, borrowed_records=False, timed_poll=False, absolute_poll=False, separate_deadlines=False, readiness_checkpoint=False, fixed_checkpoint_record=False, padded_notification=False, prearmed_notification=False, cover_transport=False, local_receipt_cut=False, prepare_at_cut=False, public_dispatcher=False, mailbox_admission=False, prepared_mailbox=False, fixed_worker_stack=False, independent_service_poll=False, uniform_reply_failure=False):
    if prepared_mailbox and not mailbox_admission:
        raise ValueError("--prepared-mailbox requires --mailbox-admission")
    if mailbox_admission and not (public_dispatcher and cover_transport):
        raise ValueError("--mailbox-admission requires the public dispatcher cover client")
    if public_dispatcher and not prepare_at_cut:
        raise ValueError("--public-dispatcher requires --prepare-at-cut")
    if prepare_at_cut and (not prearmed_notification or (cover_transport and not local_receipt_cut)):
        raise ValueError("--prepare-at-cut requires prearmed notification and a local receipt for cover transport")
    if local_receipt_cut and not cover_transport:
        raise ValueError("--local-receipt-cut requires --cover-transport")
    if cover_transport and not prearmed_notification:
        raise ValueError("--cover-transport requires --prearmed-notification")
    if prearmed_notification and not padded_notification:
        raise ValueError("--prearmed-notification requires --padded-notification")
    if padded_notification and not fixed_checkpoint_record:
        raise ValueError("--padded-notification requires --fixed-checkpoint-record")
    if fixed_checkpoint_record and not readiness_checkpoint:
        raise ValueError("--fixed-checkpoint-record requires --readiness-checkpoint")
    if readiness_checkpoint and not timed_request:
        raise ValueError("--readiness-checkpoint requires --timed-request")
    if independent_service_poll and not separate_deadlines:
        raise ValueError("--independent-service-poll requires --separate-deadlines")
    if separate_deadlines and not absolute_poll:
        raise ValueError("--separate-deadlines requires --absolute-poll")
    if absolute_poll and not timed_poll:
        raise ValueError("--absolute-poll requires --timed-poll")
    if timed_poll and not timed_response:
        raise ValueError("--timed-poll requires --timed-response")
    runpy.run_path(str(HERE.parent / "padded-x86-nitro/stage.py"))["stage"](dest)
    if fixed_worker_stack:
        examples = dest / "examples"
        if examples.is_symlink():
            origin = examples.resolve(strict=True)
            examples.unlink()
            shutil.copytree(origin, examples)
        helper = examples / "mailbox_support"
        helper.mkdir()
        shutil.copyfile(HERE / "worker_stack.rs", helper / "stack.rs")
        worker = examples / "v3_mailbox_worker.rs"
        replace(worker, '#[cfg(target_os = "linux")]\nfn run',
                '#[cfg(target_os = "linux")]\n#[path = "mailbox_support/stack.rs"] mod worker_stack;\n'
                '#[cfg(target_os = "linux")]\nfn run')
        replace(worker, '    if unsafe { mlockall(1) }', '    worker_stack::prepare()?;\n    if unsafe { mlockall(1) }')
    if integer_divider or borrowed_records:
        # The common stage links src to the shared checkout. Materialize
        # this overlay before installing the service-only implementation.
        src = dest / "src"
        if src.is_symlink():
            origin = src.resolve(strict=True)
            src.unlink()
            shutil.copytree(origin, src)
    if integer_divider:
        shutil.copyfile(HERE / "binary32_div.rs", dest / "src/v3_binary32_div.rs")
        with (dest / "src/lib.rs").open("a") as lib:
            lib.write('\n#[cfg(target_env = "musl")] mod v3_binary32_div;\n')
        replace(dest / "src/native_float.rs", "{ a / b }", """{
    #[cfg(target_env = "musl")]
    { f32::from_bits(crate::v3_binary32_div::v3_div_bits(a.to_bits(), b.to_bits())) }
    #[cfg(not(target_env = "musl"))]
    { a / b }
}""")
    tee = dest / "tee"
    producer = tee / "producer"
    shutil.copyfile(HERE / "producer.rs", producer / "src/v3.rs")
    if borrowed_records:
        subprocess.run(["git","apply","--no-index",
                        str(HERE / "borrowed-records.patch")],cwd=dest,check=True,
                       env={**os.environ,"GIT_CEILING_DIRECTORIES":str(dest.resolve().parent)})
    with (producer / "src/lib.rs").open("a") as lib:
        lib.write("\npub mod v3;\n")
    for manifest in (producer / "Cargo.toml", tee / "nitro/Cargo.toml"):
        replace(manifest, 'features = ["decoder", "tokenizer"]', 'features = ["v3-oblivious"]')
    replace(tee / "nitro/Cargo.toml", 'client = ["dep:openssl",', 'client = ["dep:confined-inference", "dep:openssl",')
    replace(tee / "boundary/src/preimage.rs", 'config/padded-v1', 'config/hidden-v3')
    src = tee / "nitro/src"
    cfg = src / "config.rs"
    replace(cfg, 'pub const MAX_INPUT: usize = 16 * 1024;', 'pub const MAX_INPUT: usize = 64;')
    start = cfg.read_text().index('#[cfg(feature="service")]')
    end = cfg.read_text().index('#[derive(Clone, Serialize',start)
    cfg.write_text(cfg.read_text()[:start] + '''pub const CHANNEL: ServiceConfig = ServiceConfig {
    max_request_bytes: confined_inference::v3_wire::REQUEST_BYTES as u32,
    max_response_bytes: confined_inference::v3_wire::RESPONSE_BYTES as u32,
};

''' + cfg.read_text()[end:])
    protocol = src / "protocol.rs"
    replace(protocol, "producer:&mut confined_producer::Producer<'_,F>", "producer:&mut confined_producer::v3::Producer<'_,F>")
    if timed_response:
        module = src / "protocol/response_release.rs"
        module.parent.mkdir(exist_ok=True)
        shutil.copyfile(HERE / "response_release.rs", module)
        replace(protocol, '#[cfg(feature="service")]\npub fn serve_model',
                '#[cfg(feature="service")]\nmod response_release;\n\n#[cfg(feature="service")]\npub fn serve_model')
        replace(protocol, "    match ready.serve::<_,_,ReceiptHash>(&mut io,producer,",
                """    let mut gated=response_release::ResponseStream::new(stream,incoming.len());
    let mut io=Checked::new(StreamIo(&mut gated));
    let outcome=ready.serve::<_,_,ReceiptHash>(&mut io,producer,""")
        replace(protocol, "response.as_mut_slice(),tx.as_mut_slice(),&mut wire) {",
                """response.as_mut_slice(),tx.as_mut_slice(),&mut wire);
    gated.finish()?;
    match outcome {""")
    service = src / "bin/service.rs"
    replace(service, 'inference::Workspace::new()', 'inference::V3Workspace::new()')
    if timed_poll:
        subprocess.run(["git","apply","--no-index",str(HERE / "timed-poll.patch")],
                       cwd=dest,check=True,env={**os.environ,"GIT_CEILING_DIRECTORIES":str(dest.resolve().parent)})
    if absolute_poll:
        module = src / "protocol/response_release.rs"
        prior = module.read_text()
        start = prior.index("#[derive(Default)]\npub struct PollDeadline")
        end = prior.index("enum Gate {", start)
        deadline = (HERE / ("separate_deadlines.rs" if separate_deadlines else "absolute_poll.rs")).read_text()
        if independent_service_poll:
            deadline = (HERE / "independent_service_poll.rs").read_text()
        module.write_text(prior[:start] + deadline + "\n" + prior[end:])
        replace(module, "use std::time::{Duration, Instant};", "")
        replace(module, "const DELAY: Duration = Duration::from_secs(180);", "const DELAY_SECONDS: i64 = 180;")
        if separate_deadlines:
            replace(module, "Gate::Waiting => self.deadline.wait()?", "Gate::Waiting => self.deadline.wait_response()?")
        manifest = tee / "nitro/Cargo.toml"
        replace(manifest, 'service = [', 'service = ["dep:nix", ')
        replace(manifest, 'vsock = "0.5"', 'vsock = "0.5"\nnix = { version = "=0.31.4", default-features = false, features = ["time"], optional = true }')
        replace(tee / "Cargo.lock", ' "libc",\n "openssl",', ' "libc",\n "nix 0.31.4",\n "openssl",')
    if independent_service_poll:
        replace(manifest, 'features = ["time"], optional = true', 'features = ["time", "poll", "socket"], optional = true')
        replace(module, "use std::cell::OnceCell;\n", "")
        replace(service, "os::fd::AsRawFd", "os::fd::AsFd")
        replace(service, "let fd = stream.as_raw_fd();", "let fd = stream.as_fd().try_clone_to_owned()?;")
        replace(service, "let deadline = protocol::PollDeadline::default();", "let deadline = protocol::PollDeadline::new(fd);")
        text = service.read_text()
        start = text.index("    let mut producer=workspace.producer(model.bytes(),|| {")
        end = text.index('    }).map_err(|_|"producer")?;', start) + len('    }).map_err(|_|"producer")?;')
        if text[start:end].count("libc::poll(&mut pfd,1,0)") != 1:
            raise ValueError("unexpected service cancellation poll")
        service.write_text(text[:start] + '    let mut producer=workspace.producer(model.bytes(),|| deadline.cancelled()).map_err(|_|"producer")?;' + text[end:])
        runpy.run_path(str(HERE / "stage_supervised_model.py"))["install"](src / "protocol.rs")
    with (src / "inference.rs").open("a") as inference:
        inference.write('''
pub struct V3Workspace {
    cache: Zeroizing<Vec<u32>>,
    logits: Zeroizing<Vec<f32>>,
}
impl V3Workspace {
    pub fn new() -> Result<Self,ServiceError> {
        let capacity = confined_inference::v3_prompt::PREFILL_SLOTS + 2;
        let layout = qwen3::workspace_plan(capacity,2,usize::MAX).ok_or(ServiceError::Failed)?;
        Ok(Self { cache:Zeroizing::new(vec![0;layout.cache_words]),
            logits:Zeroizing::new(vec![0.0;qwen3::VOCAB]) })
    }
    pub fn producer<'a,F:FnMut()->bool>(&'a mut self,weights:&'a[u8],poll:F)
        -> Result<confined_producer::v3::Producer<'a,F>,ServiceError> {
        confined_producer::v3::Producer::new(weights,&mut self.cache,&mut self.logits,poll)
            .map_err(|_| ServiceError::Failed)
    }
}
''')
    client = src / "bin/client.rs"
    replace(client,'let tokens = args[3].parse()?;', '''if args[3] != "2" { return Err("V3 requires a two-token budget".into()); }''')
    replace(client, '[0, 1, 4097, MAX_INPUT]', '[0, 1, MAX_INPUT / 2, MAX_INPUT]')
    text = client.read_text()
    start = text.index('    let body = protocol::encode_request(')
    end = text.index('    Ok(())',start)
    client.write_text(text[:start] + '''    use confined_inference::{v3_prompt, v3_wire};
    let mut ids = Zeroizing::new([0u32; v3_prompt::PREFILL_SLOTS]);
    let used = v3_prompt::prepare(std::str::from_utf8(&input)?, &mut ids)
        .map_err(|_| "V3 input rejected")?;
    drop(input);
    let mut body = Zeroizing::new([0u8; v3_wire::REQUEST_BYTES]);
    v3_wire::encode_request(&ids,used as u32,&mut body);
    drop(ids);
    let response = protocol::request(&mut stream,session,body.as_slice());
    drop(stream);
    let response = response?;
    drop(body);
    if response.status() != ResponseStatus::Complete { return Err("V3 channel failure".into()); }
    let mut tokens = Zeroizing::new([0u32; 2]);
    let mut text = Zeroizing::new([0u8; v3_wire::DELIVERY_CAPACITY]);
    let reply = v3_wire::decode_for_delivery(response.body().try_into()?,&mut tokens,text.as_mut_slice());
    if reply.disposition != v3_wire::ReplyDisposition::Answer {
        return Err(reply_failure(reply.disposition));
    }
    release_response(response.status(),&text[..reply.len],|| unbuffered(&std::io::stdout()))?;
''' +text[end:])

    if uniform_reply_failure:
        replace(client, "reply_failure(reply.disposition)", "Box::new(NoReply)")
        failure = """#[derive(Debug)]
struct NoReply;
impl std::fmt::Display for NoReply {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("V3 request failed")
    }
}
impl std::error::Error for NoReply {}"""
    else:
        failure = """#[cold]
#[inline(never)]
fn reply_failure(status: confined_inference::v3_wire::ReplyDisposition) -> Box<dyn std::error::Error> {
    let message = if status == confined_inference::v3_wire::ReplyDisposition::Refused {
        "V3 request failed"
    } else { "V3 decode failed" };
    message.into()
}"""
    replace(client, "fn run() ->", failure + "\n\nfn run() ->")

    if timed_request:
        # Keep the historical measured clients reproducible. The release-gated
        # client targets the trusted Linux host used by the native profile.
        module = src / "bin/request_release/mod.rs"
        module.parent.mkdir()
        shutil.copyfile(HERE / "request_release.rs", module)
        replace(client, "fn run() ->", "mod request_release;\n\nfn run() ->")
        text = client.read_text()
        begin = text.index("    let input = read_prompt")
        end = text.index("    let response = protocol::request", begin)
        preparation = text[begin:end]
        allocation = "    let mut body = Zeroizing::new([0u8; v3_wire::REQUEST_BYTES]);"
        preparation = preparation.replace(allocation + "\n", "").replace(",&mut body);", ",body);")
        helper = ("fn prepare_request(body: &mut [u8; confined_inference::v3_wire::REQUEST_BYTES]) "
                  "-> Result<(), Box<dyn std::error::Error>> {\n" + preparation + "    Ok(())\n}\n\n")
        text = text[:begin] + """    use confined_inference::v3_wire;
    let release = request_release::RequestRelease::after_authentication()?;
    let mut body = Zeroizing::new([0u8; v3_wire::REQUEST_BYTES]);
    let prepared = prepare_request(&mut body);
    release.wait()?;
    prepared?;
""" + text[end:]
        # An explicit by-value drop can move the array to a temporary before
        # wiping it. Keep the wire plaintext in its original caller slot.
        text = text.replace("    drop(body);", "    zeroize::Zeroize::zeroize(body.as_mut_slice());")
        client.write_text(text.replace("fn run() ->", helper + "fn run() ->", 1))

    if readiness_checkpoint:
        module = src / "bin/client_checkpoint/mod.rs"
        module.parent.mkdir()
        shutil.copyfile(HERE / "client_checkpoint.rs", module)
        replace(client, "mod request_release;", "mod request_release;\nmod client_checkpoint;")
        replace(client, """    let response = protocol::request(&mut stream,session,body.as_slice());
    drop(stream);""", """    let plaintext = body.as_slice();
    let response = client_checkpoint::request(move || {
        protocol::request(&mut stream, session, plaintext)
    }, |response| {
        if response.status() != ResponseStatus::Complete { return false; }
        let Ok(record) = <&[u8; v3_wire::RESPONSE_BYTES]>::try_from(response.body()) else { return false; };
        let padded_error = record[..4] == v3_wire::ANSWER.to_be_bytes() &&
            record[4..].iter().all(|byte| *byte == 0);
        padded_error || v3_wire::decode_reply(record).is_some()
    });""")

    if fixed_checkpoint_record:
        module = src / "bin/client_checkpoint/record.rs"
        shutil.copyfile(HERE / "checkpoint_record.rs", module)
        with (module.parent / "mod.rs").open("a") as checkpoint:
            checkpoint.write("\npub mod record;\n")
        replace(client, """        let padded_error = record[..4] == v3_wire::ANSWER.to_be_bytes() &&
            record[4..].iter().all(|byte| *byte == 0);
        padded_error || v3_wire::decode_reply(record).is_some()""",
                "        client_checkpoint::record::qualifies(record)")

    if padded_notification:
        directory = src / "bin/client_checkpoint"
        shutil.copyfile(HERE / "checkpoint_delay.rs", directory / "delay.rs")
        module = directory / "mod.rs"
        replace(module, "pub mod record;", "pub mod record;\nmod delay;")
        replace(module, "        if observer.send(", "        delay::wait(deadline)?;\n        if observer.send(")

    if prearmed_notification:
        directory = src / "bin/client_checkpoint"
        shutil.copyfile(HERE / "checkpoint_timerfd.rs", directory / "timerfd.rs")
        shutil.copyfile(HERE / "simulate_prearmed_notification.rs",
                        tee / "nitro/examples/simulate_prearmed_notification.rs")
        delay = directory / "delay.rs"
        replace(delay, "fn wait(deadline: u64) -> io::Result<()>", "fn draw_target(deadline: u64) -> io::Result<u64>")
        replace(delay, "    super::wait(at)", "    Ok(at)")
        module = directory / "mod.rs"
        text = module.read_text()
        module.write_text(text[:text.index("fn wait(deadline:")] + text[text.index("pub fn request<"):])
        replace(module, "mod delay;", "mod delay;\nmod timerfd;")
        replace(module, "    let slot = Mutex::new(None);",
                "    let mut timer = timerfd::Armed::new(deadline)?;\n    let slot = Mutex::new(None);")
        replace(module, "        wait(deadline)?;", "        timer.wait()?;")
        replace(module, "        delay::wait(deadline)?;\n", "")

    if prepared_mailbox:
        # The private subprocess uses the genuine client's exact read and
        # preparation functions before the cover-specific substitutions below.
        genuine = client.read_text()
        reader = genuine[genuine.index("fn unbuffered("):genuine.index("struct ClientOutput")]
        prepare = genuine[genuine.index("fn prepare_request("):genuine.index("fn run()")]
        helper = src / "bin/mailbox-encode.rs"
        helper.write_text("""use confined_nitro::config::MAX_INPUT;
use std::{io::{Read, Write}, os::fd::AsFd};
use zeroize::Zeroizing;

""" + reader + prepare + """
fn main() -> std::io::Result<()> {
    let mut body = Zeroizing::new([0u8; confined_inference::v3_wire::REQUEST_BYTES]);
    if prepare_request(&mut body).is_err() { body.fill(0); }
    std::io::stdout().write_all(body.as_slice())
}
""")
        manifest = src.parent / "Cargo.toml"
        with manifest.open("a") as output:
            output.write('\n[[bin]]\nname = "mailbox-encode"\npath = "src/bin/mailbox-encode.rs"\nrequired-features = ["client"]\n')

    if cover_transport:
        # Separate simulator binary. Its only application input is the ideal
        # readiness byte. The network worker always submits the public cover.
        replace(client, "read_prompt(unbuffered(&std::io::stdin())?)?",
                'read_prompt(b"hello".as_slice())?')
        text = client.read_text()
        begin = text.index("    let response = response?;")
        end = text.index("    Ok(())", begin)
        client.write_text(text[:begin] + """    response?;
    zeroize::Zeroize::zeroize(body.as_mut_slice());
""" + text[end:])
        text = module.read_text()
        signature = "qualifying: impl FnOnce(&T) -> bool + Send) -> io::Result<T>"
        if text.count(signature) != 2:
            raise ValueError("different checkpoint result types")
        module.write_text(text.replace(signature,signature.replace("Result<T>", "Result<()>")))
        replace(module, "        if observer.send(&[u8::from(record.is_some())])? != 1 {", """        use std::io::Read;
        let mut bit = [0u8; 1];
        super::unbuffered(&std::io::stdin())?.read_exact(&mut bit)?;
        if bit[0] > 1 { return Err(io::Error::other("invalid ideal readiness")); }
        if observer.send(&bit)? != 1 {""")
        replace(module, '        record.ok_or_else(|| io::Error::other("no addressed record at checkpoint"))',
                """        drop(record);
        if bit[0] == 1 { Ok(()) } else { Err(io::Error::other("no addressed record at checkpoint")) }""")

    if local_receipt_cut:
        # Successful protocol::request completed the matching local receipt.
        # Cover response contents are unrelated to genuine-record eligibility.
        text = client.read_text()
        start = text.index("    }, |response| {",text.index("let response = client_checkpoint::request"))
        end = text.index("    });",start) + len("    });")
        client.write_text(text[:start]+"    }, |_| true);"+text[end:])
        replace(module,"        use std::io::Read;", "        use std::io::{Read,Write};")
        replace(module,"        super::unbuffered(&std::io::stdin())?.read_exact(&mut bit)?;", """        let mut port = super::unbuffered(&std::io::stdin())?;
        let local_receipt = u8::from(record.is_some());
        port.write_all(&[local_receipt])?;
        port.read_exact(&mut bit)?;""")
        replace(module,"        if bit[0] > 1 {", "        if bit[0] > local_receipt {")

    if prepare_at_cut:
        timer = module.parent / "timerfd.rs"
        replace(timer,"        let target = super::delay::draw_target(deadline)?;",
                """        Self::at(super::delay::draw_target(deadline)?)
    }

    pub(super) fn at(target: u64) -> io::Result<Self> {""")
        replace(module,"    let slot = Mutex::new(None);",
                "    let mut cutoff = timerfd::Armed::at(deadline)?;\n    let slot = Mutex::new(None);")
        replace(module,"        timer.wait()?;", "        cutoff.wait()?;")
        send = "        if observer.send("
        replace(module,send,"        timer.wait()?;\n"+send)

    if public_dispatcher:
        shutil.copyfile(HERE/"checkpoint_dispatcher.rs",module.parent/"dispatcher.rs")
        # A standalone executable checks misses and backpressure on the
        # same private latch and dispatcher as the enrolled client.
        example=tee/"nitro/examples/check_public_dispatcher"
        example.mkdir()
        impl=(HERE/"checkpoint_dispatcher.rs").read_text()
        (example/"dispatcher.rs").write_text(impl+"\n"+(HERE/"dispatcher_controls.rs").read_text())
        (example/"main.rs").write_text("""use std::io;
#[path="../../src/bin/client_checkpoint/timerfd.rs"] mod timerfd;
mod dispatcher;
fn monotonic_ns()->io::Result<u64> {
    let mut t=libc::timespec{tv_sec:0,tv_nsec:0};
    if unsafe {libc::clock_gettime(libc::CLOCK_MONOTONIC,&mut t)}!=0 {return Err(io::Error::last_os_error());}
    Ok(t.tv_sec as u64*1_000_000_000+t.tv_nsec as u64)
}
fn main()->io::Result<()> { dispatcher::controls() }
""")
        replace(module,"mod delay;", "mod dispatcher;")
        replace(timer,"    #[inline(never)]\n    pub(super) fn new(deadline: u64) -> io::Result<Self> {\n        Self::at(super::delay::draw_target(deadline)?)\n    }\n\n","")
        replace(module,"    let mut timer = timerfd::Armed::new(deadline)?;",
                "    let (dispatcher,timer) = dispatcher::Dispatcher::new(deadline)?;")
        replace(module,"        cutoff.wait()?;", """        let public= &dispatcher;
        let release=thread::Builder::new().spawn_scoped(scope,move || public.dispatch(timer,observer))?;
        cutoff.wait()?;""")
        bit="bit[0]" if cover_transport else "u8::from(record.is_some())"
        old="&bit" if cover_transport else "&[u8::from(record.is_some())]"
        replace(module,'        timer.wait()?;\n        if observer.send('+old+')? != 1 {\n            return Err(io::Error::other("incomplete checkpoint disclosure"));\n        }',
                "        dispatcher.latch("+bit+")?;\n        release.join().map_err(|_| io::Error::other(\"public dispatcher stopped\"))??;")

    if mailbox_admission:
        # Only this client variant sends the local owner its admission cue.
        # The enclave service and authenticated frames keep the same formats.
        replace(protocol, "    let established=session.into_established();", """    request_with_admission(stream, session, body, || Ok(()))
}
pub fn request_with_admission(
    stream: &mut (impl Read + Write),
    session: ClientSession,
    body: &[u8],
    admitted: impl FnOnce() -> io::Result<()>,
) -> io::Result<Response> {
    let established=session.into_established();""")
        replace(protocol, "    let mut response_wire=vec![0;r+34];",
                "    admitted()?;\n    let mut response_wire=vec![0;r+34];")
        replace(src / "bin/client.rs", "protocol::request(&mut stream, session, plaintext)",
                """protocol::request_with_admission(&mut stream, session, plaintext, || {
            unbuffered(&std::io::stdin())?.write_all(b"A")
        })""")

    if prepared_mailbox:
        replace(client, '    let input = read_prompt(b"hello".as_slice())?;',
                """    let mut owner = unbuffered(&std::io::stdin())?;
    owner.write_all(b"P")?;
    let mut accepted = [0u8; 1];
    owner.read_exact(&mut accepted)?;
    if accepted != [1] {
        return Err("private prompt preparation failed".into());
    }
    let input = read_prompt(b"hello".as_slice())?;""")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("--integer-divider", action="store_true")
    cli.add_argument("--timed-request", action="store_true")
    cli.add_argument("--timed-response", action="store_true")
    cli.add_argument("--borrowed-records", action="store_true")
    cli.add_argument("--timed-poll", action="store_true")
    cli.add_argument("--absolute-poll", action="store_true")
    cli.add_argument("--separate-deadlines", action="store_true")
    cli.add_argument("--independent-service-poll", action="store_true")
    cli.add_argument("--readiness-checkpoint", action="store_true")
    cli.add_argument("--fixed-checkpoint-record", action="store_true")
    cli.add_argument("--padded-notification", action="store_true")
    cli.add_argument("--public-dispatcher",action="store_true")
    cli.add_argument("--prepare-at-cut",action="store_true")
    cli.add_argument("--local-receipt-cut", action="store_true")
    cli.add_argument("--cover-transport", action="store_true")
    cli.add_argument("--prearmed-notification", action="store_true")
    cli.add_argument("--mailbox-admission", action="store_true")
    cli.add_argument("--prepared-mailbox", action="store_true")
    cli.add_argument("--fixed-worker-stack", action="store_true")
    args = cli.parse_args()
    stage(args.source, args.integer_divider, args.timed_request, args.timed_response, args.borrowed_records, args.timed_poll, args.absolute_poll, args.separate_deadlines, args.readiness_checkpoint, args.fixed_checkpoint_record, args.padded_notification, args.prearmed_notification, args.cover_transport, args.local_receipt_cut, args.prepare_at_cut, args.public_dispatcher, args.mailbox_admission, args.prepared_mailbox, args.fixed_worker_stack, args.independent_service_poll)
