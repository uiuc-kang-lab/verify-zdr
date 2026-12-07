"""Instrument original expressions at their single generation sites with erased logs."""
from pathlib import Path
import importlib.util
import shutil

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
BOUNDARY=ROOT/'tee/boundary/src'


def once(text,old,new):
    if text.count(old)!=1:
        raise ValueError(old)
    return text.replace(old,new)


def stage(work):
    spec=importlib.util.spec_from_file_location("padded_config",PROOF/'padded-profile-binding/stage.py')
    profile=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(profile)
    (work/'preimage.rs').write_text(profile.stage_preimage((BOUNDARY/'preimage.rs').read_text()))
    shutil.copyfile(HERE/'order.rs',work/'order.rs')
    lib=work/'lib.rs'
    h=(BOUNDARY/'handshake.rs').read_text()
    cut=h.index('pub trait Crypto')
    (work/'handshake.rs').write_text('use vstd::prelude::*;use crate::composition::{Transport,Failure};pub use confined_boundary::handshake::{Session,Endpoint};verus! {\n'+h[cut:])
    lib.write_text('extern crate alloc;pub mod handshake;pub use confined_boundary::{offer,composition,freshness,same_digest}; pub mod order;pub mod noise;pub mod server;pub mod preimage;\n')
    server=(BOUNDARY/'server.rs').read_text()
    begin=server.index('pub fn start<P:Primitives>')
    start=server[begin:server.index('\n}\n',begin)+3]
    sig,body=start.split('\n{\n',1)
    body=once(body,'let (private,key)=match primitives.generate()', '''let pair=static_draw(primitives,Tracked(log));
    proof {assert(config@==deployment[3]@);assert(config==P::digest(preimage::configuration_input(request,response)));assert(eligible::<P>(*deployment,request,response));}
    let (private,key)=match pair''')
    sig=sig[:sig.index('    ensures')]
    sig=once(sig,'pub fn start<','pub fn start_logged<')
    sig=once(sig,'request:u32,response:u32)','request:u32,response:u32,Tracked(log):Tracked<&mut Log>)')
    static='''
use crate::order::{Log,Event};
pub open spec fn eligible<P:Primitives>(d:[Key;4],q:u32,r:u32)->bool {
    0<q<=offer::MAX_APPLICATION && 0<r<=offer::MAX_APPLICATION && P::digest(preimage::configuration_input(q,r))@==d[3]@
}
type Key=[u8;32];
fn static_draw<P:Primitives>(p:&mut P,Tracked(log):Tracked<&mut Log>)->(pair:Option<(P::Private,Key)>)
    ensures final(log).events==old(log).events.push(Event::Static(match pair {Some((_,k))=>Some(k),None=>None})),
        match pair {Some((s,k))=>P::keypair(s,k),None=>true},
{
    let pair=p.generate();
    proof {log.events=log.events.push(Event::Static(match pair {Some((_,k))=>Some(k),None=>None}));}
    pair
}
'''
    ensures='''    ensures
        if eligible::<P>(*deployment,request,response) {
            final(log).events==old(log).events.push(final(log).events.last()) && final(log).events.last() is Static
        } else {final(log).events==old(log).events},
        result matches Some(s) ==> s.valid() && final(log).events==old(log).events.push(Event::Static(Some(s.session().key))),
        result.is_some() ==> final(log).events.last()!=Event::Static(None),
'''
    server=server[:-2]+static+sig+ensures+'{\n'+body+'}\n'
    (work/'server.rs').write_text(server)
    noise=(BOUNDARY/'noise_nk.rs').read_text()
    begin=noise.index('pub fn finish_responder<P:')
    finish=noise[begin:noise.index('\n}\n',begin)+3]
    sig,body=finish.split('\n{\n',1)
    sig=sig[:sig.index('    ensures')]
    sig=once(sig,'fn finish_responder<','fn finish_logged<')
    sig=once(sig,'second:&mut[u8;48])','second:&mut[u8;48],Tracked(log):Tracked<&mut Log>)')
    body=once(body,'match r.p.generate()', 'match ephemeral_draw(&mut r.p,Tracked(log))')
    helpers='''
use crate::order::{Log,Event};
fn ephemeral_draw<P:Primitives>(p:&mut P,Tracked(log):Tracked<&mut Log>)->(out:Option<P::Secret>)
    ensures final(log).events==old(log).events.push(Event::Ephemeral(match out{Some(k)=>Some(k.view()),None=>None})),
        out matches Some(k) ==> k.view().len()==32,
{
    let out=p.generate();
    proof {log.events=log.events.push(Event::Ephemeral(match &out{Some(k)=>Some(k.view()),None=>None}));}
    out
}
'''
    ensures='''    ensures
        if accepts_packet::<P>(r.chaining(),r.transcript_hash(),r.private(),first@) {
            final(log).events==old(log).events.push(final(log).events.last()) && final(log).events.last() is Ephemeral
        } else {final(log).events==old(log).events},
        result.is_some() ==> final(log).events.last()!=Event::Ephemeral(None),
        result matches Some(c) ==> {
            &&& c.session()==r.session() && c.transcript()==seq![first@,final(second)@]
            &&& exists|e:Seq<u8>|final(log).events==#[trigger] old(log).events.push(Event::Ephemeral(Some(e)))
                && e.len()==32 && final(second)@.take(32)==P::public_model(e)
        },
'''
    # The successful write uses public(&ephemeral), which returns an actual [u8;32].
    noise=once(noise,'ok ==> write_relation::<P>', 'ok ==> P::public_model(secret.view()).len()==32,ok ==> write_relation::<P>')
    body=once(body,'let mut packet=[0u8;48];','proof {assert(second@.take(32) =~= P::public_model(ephemeral.view()));assert(log.events.last()==Event::Ephemeral(Some(ephemeral.view())));}\n    let mut packet=[0u8;48];')
    begin=noise.index('pub fn finish_responder<P:')
    noise=noise[:begin]+helpers+sig+ensures+'{\n'+body+noise[begin:]
    (work/'noise.rs').write_text(noise)
    return lib
