"""Stage original completion operations with a ghost receipt-writer observation."""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"changed source anchor: {old!r}")
    return text.replace(old, new)


def checked_variant(path, start, end, transform):
    source = path.read_text()
    left = source.index(start)
    right = source.index(end, left)
    original = source[left:right]
    path.write_text(source[:right] + "\n" + transform(original) + source[right:])


def checkpoint(source):
    source = once(source, "fn complete<", "fn complete_checked<")
    source = once(source, "Ghost(s):Ghost<e::State<()>>)", "Ghost(s):Ghost<e::State<()>>, ok:&mut Ghost<bool>)")
    source = once(source, "ensures ", "ensures final(io).received()==old(io).received(), final(ok)@ == out.is_some(), ")
    # Observe the result of the original approved writer and the authenticated
    # stock bytes before the function tests either or returns any private data.
    source = once(source, "if held.address.attempt", "proof {*ok=Ghost(false);}\n    if held.address.attempt")
    call = "held.awaiting.deliver::<I,D>(io,wire,scratch,dest)"
    source = once(source, "if " + call + "!=", "let delivered=" + call + ";\n    "
                  "proof {*ok=Ghost(delivered==Some((0u8,10usize)) && dest@.take(10)==dummy());}\n    if delivered!=")
    return once(source, "if dest[..10]!=stock[..] {return None;}",
                "if dest[..10]!=stock[..] {proof {assert(stock@ =~= dummy()); "
                "assert(dest@.take(10) =~= dest@.subrange(0,10));} return None;}")


def registry(source):
    source = once(source, "fn complete<", "fn complete_checked<")
    source = once(source, "dest:&mut[u8])", "dest:&mut[u8], ok:&mut Ghost<bool>)")
    source = once(source, "ensures ", "ensures final(io).received()==old(io).received(), final(ok)@ == out.is_some(), ")
    source = once(source, "if a.socket>=", "proof {*ok=Ghost(false);}\n        if a.socket>=")
    return once(source, "ret::complete::<P,I,D>(h,a,io,wire,scratch,dest,Ghost(s))",
                "ret::complete_checked::<P,I,D>(h,a,io,wire,scratch,dest,Ghost(s),ok)")


def exchange(source):
    source = once(source, "fn poll<", "fn poll_checked<")
    source = once(source, "dest:&mut[u8])", "dest:&mut[u8], ok:&mut Ghost<bool>)")
    source = once(source, "ensures ", "ensures final(io).received()==old(io).received(), final(ok)@ == out.is_some(), ")
    return once(source, "self.registry.complete::<I,D>(a,io,frame,scratch,dest)",
                "self.registry.complete_checked::<I,D>(a,io,frame,scratch,dest,ok)")


def install(lib, article):
    checked_variant(lib.with_name("protected_comparison.rs"), "pub fn complete<",
                    "\npub proof fn publication", checkpoint)
    reg = lib.with_name("registry.rs")
    checked_variant(reg, "    pub fn complete<", "\n}\n}", registry)
    checked_variant(reg, "    pub fn poll<", "\n}\n}", exchange)
    source = article.read_text()
    tail = source[source.index("    let mut actual=[0u8;61474];"):source.index("\n}\n\npub struct Pool")]
    tail = once(tail, "x.poll::<I,D>(a,&mut r.client,&actual,&mut tx,&mut response)",
                "x.poll_checked::<I,D>(a,&mut r.client,&actual,&mut tx,&mut response,writer)")
    socket = lib.with_name("vm2_socket.rs")
    socket.write_text(once((HERE / "socket.rs").read_text(), "// ORIGINAL_RESPONSE_READER", tail))
    article.write_text(source + '\n#[path="vm2_socket.rs"] pub mod vm2_socket;\n')
    return socket
