"""Compare full ordinary operation sequences before and after adding the ghost result."""
from pathlib import Path
import hashlib
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ERASURE = runpy.run_path(str(ROOT / "proof/offer-verifier-queries/erasure.py"))
VISIBLE = runpy.run_path(str(ROOT / "proof/interrupted-service-response/binding.py"))["visible"]


def operations(source, name):
    return VISIBLE(ERASURE["body"](source, name))


def digest(tokens):
    return hashlib.sha256("\n".join(tokens).encode()).hexdigest()


def check(before, lib):
    # The intermediary 'serviced' result exists to snapshot the actual transport
    # before either match arm returns. Inline exactly that local in the token view.
    for name in ("effects.rs","interrupted_service_response.rs"):
        if not lib.with_name(name).read_text().startswith(before[name]):
            raise ValueError("different original returning endpoint " + name)
    body=ERASURE["body"](lib.with_name("effects.rs").read_text(), "serve_retaining")
    clause="hide(crate::service_request_open_prefix::origin);"
    if body.count(clause)!=1:
        raise ValueError("different local proof transparency")
    sample = """let ghost before=transport;
        let mut gate=Gate::new();
        let serviced=composition::serve(&mut gate,&mut transport,handler,&incoming[..count],&mut request[..count-16],
            response,encrypted,request_limit as usize,response_limit as usize);
        proof {
            let cipher=incoming@.take(count as int);
            let stamp=crate::service_request_open_prefix::sample(before,transport,cipher,challenge,io.received());
            *observed=Ghost(stamp);"""
    all_tokens = ERASURE["tokens"](body)
    anchor = ERASURE["tokens"](sample)
    if sum(all_tokens[i:i+len(anchor)]==anchor for i in range(len(all_tokens)))!=1:
        raise ValueError("different actual pre-open/post-composition channel capture")
    if body.count("*observed=")!=2:
        raise ValueError("different number of observation writes")
    current=VISIBLE(body.replace(clause,""))
    declaration = ERASURE["tokens"]("let serviced=composition::serve(")
    use = ERASURE["tokens"]("; let n=match serviced {")
    matches = lambda row: [i for i in range(len(current)) if current[i:i+len(row)]==row]
    starts, ends = matches(declaration), matches(use)
    if len(starts)!=1 or len(ends)!=1 or current.count("serviced")!=2:
        raise ValueError("different composition result capture")
    start, end=starts[0], ends[0]
    restored = current[:start] + ERASURE["tokens"]("let n=match") + current[start+3:end] + ["{"] + current[end+len(use):]
    original = operations(before["effects.rs"], "serve")
    if restored != original:
        raise ValueError("different service operations after erasing the capture")
    composition = operations(before["composition.rs"], "serve")
    if operations(lib.with_name("composition.rs").read_text(), "serve")!=composition:
        raise ValueError("different open/handler/seal operations")
    wrapper = ERASURE["body"](lib.with_name("interrupted_service_response.rs").read_text(),"serve_retaining")
    if wrapper.count("effects::serve_retaining(io,") != 1 or wrapper.count("response,encrypted,observed);")!=1:
        raise ValueError("different wrapper forwarding")
    wrapper = wrapper.replace("effects::serve_retaining(io,", "effects::serve(io,").replace(
        "response,encrypted,observed);","response,encrypted);")
    ordinary_wrapper=operations(before["interrupted_service_response.rs"], "serve")
    if VISIBLE(wrapper)!=ordinary_wrapper:
        raise ValueError("different returning service wrapper")
    return {"actual_transport_capture":digest(anchor),"effects::serve":digest(original),"composition::serve":digest(composition),
            "interrupted_service_response::serve":digest(ordinary_wrapper)}
