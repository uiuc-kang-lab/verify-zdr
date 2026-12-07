"""Replay source-backed public header returns with the predecessor's existing authenticated peers."""
from pathlib import Path
import importlib.util
import hashlib

HERE=Path(__file__).resolve().parent


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def fixture(root,w,v):
    p=root/'proof/interleaved-issued-application'
    rt=load('returned_bank_fixture',p/'runtime.py')
    text=(p/'vectors.rs').read_text()
    start=text.index('fn prepare(');end=text.index('fn send(',start)
    parts='''type OriginalParts=(header::Header,bridge::Local<bridge::Live<noise::Primitives,HashChoiceOnly>,Pipe,ExampleHandler>,
    private_peer::PrivateWait<noise::Primitives>,Vec<u8>,Pipe,Rc<RefCell<Bus>>,Rc<RefCell<usize>>);
fn parts(owner:usize,tap:Rc<RefCell<Tap>>,bits:u16)->OriginalParts{
    // PARENT_ENROLLMENT
    bus.borrow_mut().tap=Some((owner,tap));
    (h,live,private,wire,io,bus,calls)
}
fn prepare(owner:usize,generation:usize,bits:u16,tap:Rc<RefCell<Tap>>)->(E,Rc<RefCell<Bus>>,Rc<RefCell<usize>>){
    let (h,service,peer,packet,out,bus,calls)=parts(owner,tap,bits);
    (Entry::enroll(generation,owner,h,Waiting{service,peer,packet,out}),bus,calls)
}
'''
    raw=(root/'proof/issued-header-transfer/vectors.rs').read_text()
    raw=raw[:raw.index('fn grant<')].replace('struct Tap{','struct ReturnedRaw{').replace('impl Raw for Tap {','impl Raw for ReturnedRaw {')
    text=rt.change(text,text[start:end],parts)
    text=rt.change(text,'fn main() {','fn main() {\n    returned_schedule(false);returned_schedule(true);returned_terminal();')
    source=text+'\n'+raw+'\n'+(HERE/'vectors.rs').read_text()
    here=w/'templates';here.mkdir();(here/'vectors.rs').write_text(source)
    # Both aliases denote the exact same stage (one Rust crate). Existing
    # physical FIFO helpers are compiled in the same library as the new bank.
    parent=rt.fixture(root,here,w/'fixture',w,v,w/'libconfined_boundary.rlib',load)
    return {'repeat_runs':parent['repetitions'],'schedules':2,'installed_prefix_bytes_by_owner':{'19':2,'23':3},
            'registered_addresses':[[0,7],[1,5]],'protected_owners':[19,23],'finish_order':[23,19],'successful_private_records_per_repeat':3,'stopped_after_peer_reply':1,
            'terminal_raw_returns':['Progress(0)','Failed','Progress(4)'],'new_physical_output_on_install':0,
            'fixture_templates_sha256':hashlib.sha256(source.encode()).hexdigest(),
            'compiled_fixture_sha256':parent['prelude_and_fixture_sha256'],'external_connections':0,
            'trust':'named non-Nitro fixture; no hardware evidence'}
