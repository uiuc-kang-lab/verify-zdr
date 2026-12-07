"""Replay authenticated request, response and receipt from the same registered issuer certificate."""
from pathlib import Path

import stage_socket_origin as origin

HERE = Path(__file__).resolve().parent
PROBE = HERE / "answer_probe.rs.in"
CASES = HERE / "answer_cases.rs.in"
INPUTS = (Path(__file__), PROBE, CASES, origin.certified.PROBE, origin.certified.CASES)
EXPECTED = "Both certified sockets answered the enrolled request, rejected a wrong ticket, corrupted packet and receipt, and withheld dispatch on pending flush and partial input"
once = origin.returned.joined.once


def probe():
    # Reuse the predecessor's measured handshake and pre-flush claim without changing its operations.
    src = origin.certified.PROBE.read_text()
    marker = "    assert!(parts.scheduler().second_return(ctx,real_flush));"
    if src.count(marker) != 1:
        raise ValueError("different certified prefix before the external flush return")
    src = src[:src.index(marker)] + PROBE.read_text()
    src = once(src, "pub fn socket_probe<'run,'p,'m,'w,", """#[derive(Clone,Copy,PartialEq,Eq)]
pub enum CertifiedAnswerCase{Complete,PendingFlush,ShortRequest,CorruptCiphertext,WrongTicket,WrongReceipt}
#[cfg(not(verus_keep_ghost))]
pub fn certified_answer_probe<'run,'p,'m,'w,T,""")
    src = once(src, "impl FnMut(owned::Peer<K>, &[u8])->[u8;48]", "impl FnMut(owned::Peer<K>, &[u8])->([u8;48],T)")
    src = once(src, "mut stage_second:impl FnMut(&[u8;48],&[u8;48]),host:&mut impl enrollment_io::Io,external:bool,",
               "mut stage_second:impl FnMut(T,&[u8;48],&[u8;48])->(owned::Ticket<K>,K,Vec<u8>),\n"
               "    mut observe:impl FnMut(&[u8])->[u8;32],host:&mut impl enrollment_io::Io,case:CertifiedAnswerCase,")
    src = once(src, "\n)->bool{\n", "\n)->Option<bool>{\n")
    src = once(src, "let first=stage_offer(client,&body);", "let (first,client_pending)=stage_offer(client,&body);")
    return once(src, "stage_second(&first,&second);", "let (ticket,packet_crypto,mut request)=stage_second(client_pending,&first,&second);")


def attach_native(entries):
    for app in origin.APPS:
        root = entries[app][0]
        origin.certified.add(root,'include!("protected_enrollment.rs.in");',probe())


def fixture(source):
    base = origin.certified.CASES.read_text()
    anchor = "    struct Private;"
    if base.count(anchor) != 1:
        raise ValueError("different raw callback and measured sink in the predecessor fixture")
    test = once(base[:base.index(anchor)], "pub fn certified_socket_cases(", "pub fn certified_answer_cases(") + CASES.read_text()
    test = once(test, ",noise_nk::{Primitives as _,Secret as _}", "")
    addition = test.replace("APP_CRATE",origin.APPS[0]).replace("/*prediction*/","")
    source = once(source,"mod predicted {",addition + "\nmod predicted {")
    anchor = "use committed_application::socket_prediction::Prediction;"
    addition = test.replace("APP_CRATE",origin.APPS[1]).replace("/*prediction*/","Prediction{request_body:3,response_body:3},")
    source = once(source,anchor,anchor + "\n" + addition)
    anchor = "    certified_socket_cases(&d,&model);"
    return once(source,anchor,"    certified_answer_cases(&d,&model);\n    predicted::certified_answer_cases(&d,&model);\n"
                + f'    println!("{EXPECTED}");\n' + anchor)
