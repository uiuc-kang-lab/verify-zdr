"""Hold the actual pre-open channel and returned plaintext across all service exits."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "active-record-exchange"
SUPPORT = runpy.run_path(str(HERE.parent / "owned-duplex-session/stage.py"))
once, function = SUPPORT["once"], SUPPORT["function"]


def composition(lib):
    path = lib.with_name("composition.rs")
    source = path.read_text()
    body = function(source, "pub fn serve<T: Transport")
    stronger = once(body, "    ensures final(gate).valid()", """    ensures crate::service_request_open_prefix::transition(
        old(transport),final(transport),old(handler),final(handler),ciphertext@,old(request)@.len(),maximum_request,result),
        final(gate).valid()""")
    anchor = "    if n != request.len() || !records::validate_request(request, maximum_request) {"
    stronger = once(stronger, anchor, """    proof {
        assert(request@.subrange(0,n as int) =~= request@.take(n as int));
        assert(transport.received().last()==request@.take(n as int));
        if n==request.len() {assert(request@.take(n as int) =~= request@);}
    }
""" + anchor)
    site = "    let length = encode_response(gate, response, request, completion);"
    stronger = once(stronger, site, """    proof {
        assert(accepted.skip(9) =~= accepted.subrange(9,accepted.len() as int));
        assert(handler.calls()==old(handler).calls().push((accepted.skip(9),produced,completion)));
        assert(old(handler).allowed(accepted.skip(9),produced,completion));
    }
""" + site)
    path.write_text(once(source, body, stronger))


def outer(lib):
    path = lib.with_name("effects.rs")
    src = path.read_text()
    original = function(src, "pub fn serve<I:Io,")
    marked = once(original, "pub fn serve<I:Io,", "pub fn serve_retaining<I:Io,")
    marked = once(marked, "encrypted:&mut[u8])", "encrypted:&mut[u8],observed:&mut Ghost<crate::service_request_open_prefix::Observation<ServerTransport<P>>>)")
    begin = marked.index("    ensures ")
    end = marked.index("\n{", begin)
    marked = marked[:begin] + """    ensures crate::service_request_open_prefix::coherent(final(observed)@),
        crate::service_request_open_prefix::captured::<P,H>(final(observed)@.opening,report.events@,report.result,
            old(handler),final(handler),old(io).received(),final(io).received(),final(incoming)@,deployment,maximum_request,maximum_response),
        final(handler).ready(),permitted_trace(report.events@),
        trace_of(old(io).observed(),final(io).observed(),report.events@),report.events@.len()<=3,
        report.events@.len()>0 ==> report.events@[0] is Public && report.events@[0]->Public_kind==PublicKind::Offer,
        report.events@.len()>1 ==> report.events@[1] is Public && report.events@[1]->Public_kind==PublicKind::Handshake,
        report.events@.len()==3 ==> exists|a:cut::Attempt<ServerTransport<P>>|
            #[trigger] cut::recorded::<P,H>(a,report.events@,*deployment,old(handler),final(handler),maximum_response,
                old(io).observed(),final(io).observed(),old(io).received(),final(io).received(),old(io).flushed(),final(io).flushed(),report.result),
""" + marked[end:]
    site = "    let ghost base=io.observed();"
    marked = once(marked, site, """    hide(crate::service_request_open_prefix::origin);
    proof { *observed=Ghost(crate::service_request_open_prefix::Observation{channels:None,opening:None}); }
""" + site)
    match_head = "    let n=match composition::serve("
    marked = once(marked, match_head, "    let serviced=composition::serve(")
    site = """        response,encrypted,request_limit as usize,response_limit as usize) {
        Ok(n)=>n,Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},
    };"""
    marked = once(marked, site, """        response,encrypted,request_limit as usize,response_limit as usize);
    proof {
        let cipher=incoming@.take(count as int);
        let stamp=crate::service_request_open_prefix::sample(before,transport,cipher,challenge,io.received());
        *observed=Ghost(stamp);
        if let Some(entry)=stamp.opening {
            assert(first@.take(first_len as int) =~= before.transcript()[0]);
            assert(entry.end==crate::service_request_open_prefix::cut(entry,old(io).received()));
            assert(entry.end.take(entry.end.len() as int) =~= entry.end);
            assert(crate::service_request_open_prefix::origin::<P,H>(entry,events[0].bytes(),events[1].bytes(),
                old(handler),handler,old(io).received(),incoming@,deployment,maximum_request,maximum_response)) by {
                reveal(crate::service_request_open_prefix::origin);
            }
        }
    }
    let n=match serviced {
        Ok(n)=>n,Err(e)=>return Report {result:Err(Error::Channel(e)),events:Ghost(events)},
    };""")
    # read_frame is the only subsequent operation consuming any input.
    for site in ("cut::actual_read(Err(e),request_end,io.received(),receipt@);",
                 "cut::actual_read(Ok(received),request_end,io.received(),receipt@);"):
        marked = once(marked, site, site + """
            crate::service_request_open_prefix::extend_prefix(request_end,io.received(),
                io.received().skip(request_end.len() as int));""")
    # The new result shares the original response-attempt witness. The older
    # successful-complete-exchange corollary is unnecessary for this consumer.
    anchor = "    proof {\n        crate::interrupted_service_evidence::reference::<P,H>("
    start = marked.index(anchor)
    end = SUPPORT["erase"]["block_end"](marked, marked.index("{",start))
    marked = marked[:start] + marked[end:]
    marked = once(marked,"hide(crate::duplex_response::observed);","")
    attrs = "#[verifier::spinoff_prover]\n#[verifier::rlimit(180)]\n"
    path.write_text(src + "\nverus! {\n" + attrs + marked + "\n}\n")


def wrapper(lib):
    path = lib.with_name("interrupted_service_response.rs")
    src = path.read_text()
    original = function(src, "pub fn serve<I:Io,")
    marked = once(original, "pub fn serve<I:Io,", "pub fn serve_retaining<I:Io,")
    marked = once(marked, "encrypted:&mut[u8])", "encrypted:&mut[u8],observed:&mut Ghost<crate::service_request_open_prefix::Observation<ServerTransport<P>>>)")
    marked = once(marked, "    ensures s.valid()", """    ensures crate::service_request_open_prefix::coherent(final(observed)@),
        crate::service_request_open_prefix::captured::<P,H>(final(observed)@.opening,s.data().events,s.data().result,
        &s.data().before,&s.data().after,s.data().rx,s.data().rx_after,final(incoming)@,deployment,maximum_request,maximum_response),
        s.valid()""")
    marked = once(marked, "effects::serve(io,", "effects::serve_retaining(io,")
    marked = once(marked, "request,response,encrypted);", "request,response,encrypted,observed);")
    path.write_text(src + "\nverus! {\n" + marked + "\n}\n")


def extend(lib):
    if lib.with_name("service_request_open_prefix.rs").exists():
        raise ValueError("duplicate request-open module")
    shutil.copyfile(HERE / "open.rs", lib.with_name("service_request_open_prefix.rs"))
    with lib.open("a") as out:
        out.write("\npub mod service_request_open_prefix;\n")
    composition(lib)
    outer(lib)
    wrapper(lib)
    return lib


def stage(work):
    return extend(runpy.run_path(str(PARENT / "stage.py"))["stage"](work))
