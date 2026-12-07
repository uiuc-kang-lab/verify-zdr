"""Attach a cursor theorem without changing the predecessor's ordinary instructions."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PARTIAL = "proof/partial-session-cancellation/evidence.json"
INGRESS = "proof/model-decoder/second_flight_ingress_evidence.json"
PINS = {PARTIAL: "1eb3949f83f81944cecc6e70a532112f53e8d53b75628ebdea470241e1c8f94e",
        INGRESS: "514166ee0f0e7ea465e8fa4f4f723858f1881d4273a5dac2bb511678dd6c78d6"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(value, reason):
    if not value:
        raise ValueError(reason)


def pin(path, value):
    require(sha(path) == value, f"changed source {path}")


def stage(root, work):
    pin(root/PARTIAL,PINS[PARTIAL])
    d=json.loads((root/PARTIAL).read_bytes())
    for name,v in d['inputs_sha256'].items(): pin(root/name,v)
    sys.path.insert(0,str(root/"proof/partial-session-cancellation"))
    from lifetime_stage import post,stage as parent
    entry=parent(root,work)
    for name,v in d['staged_sha256'].items(): pin(entry.with_name(name),v)
    lane=entry.with_name('application_lane.rs')
    post(lane,'client','l.read_cut()==Some(ReadStatus::Need(4))')
    post(lane,'read','event matches Transfer::Progress(buf) ==> crate::flight_progress(*old(self),*final(self),buf@)')
    post(entry,'first_flush','''applied && ok ==> (final(self).owned_lane(Side::Client,id) matches Some(l)
            && l.stage()==Stage::Reading(application_frame::Phase::SecondFlight) && l.prefix()==Seq::<u8>::empty()
            && l.read_cut()==Some(ReadStatus::Need(4)))''')
    for name in ('advance','advance_entered'):
        post(entry,name,'''old(book).lane(id) matches Some(l) ==> (final(book).lane(id) matches Some(n) && {
            &&& event matches Event::Read(Transfer::Progress(buf)) ==> flight_progress(l,n,buf@)
            &&& (event matches Event::Read(Transfer::Interrupted)) && l.read_cut().is_some()
                 && l.read_cut().unwrap() is Need ==> l==n
        })''', '    fn '+name+'(book:')
    for name in ('step','step_entered'):
        post(entry,name,'''old(self).owned_lane(side,id) matches Some(l) ==> (final(self).owned_lane(side,id) matches Some(n) && {
            &&& event matches Event::Read(Transfer::Progress(buf)) ==> flight_progress(l,n,buf@)
            &&& (event matches Event::Read(Transfer::Interrupted)) && l.read_cut().is_some()
                 && l.read_cut().unwrap() is Need ==> l==n
        })''')
    with entry.open('a') as out:
        out.write('\n'+(HERE/'cursor.rs').read_text())
    return entry
