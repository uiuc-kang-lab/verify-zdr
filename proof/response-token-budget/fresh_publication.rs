//! A fresh one-seat source session followed by one public socket-zero header command.
use crate::{fresh_request::{self,App,Start},interval_policy as ip,mixed_sizing as mixed,
    retained_publication,retained_request::Origin,signaled_sizing::Command,source_publication as raw};
use confined_boundary::{client::Primitives,composition::Handler,offer,policy::Policy,prompt::Source};
use issued_outputs::RawPort;
use joint_environment as game;
use owned_application::{self as real,borrowed_ideal_receipt::late_private_port::{Deferred,PromptResult},selected_producer::Selected};
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {
pub struct Read;
impl mixed::Environment for Read {
    type U=();
    open spec fn full(&self)->game::History<mixed::View>{Seq::empty()}
    open spec fn law(&self)->game::Env<mixed::View,((),Option<usize>)>{
        |h:game::History<mixed::View>| if h.len()==0 {Some((((),None),seq![4u8]))} else {None}
    }
    fn issue(&self)->(out:Option<Command<()>>){
        Some(Command{local:(),poll:None,signal:vec![4u8]})
    }
}
pub struct HeaderHost;
impl mixed::MixedHost for HeaderHost {
    type A=();type AView=();type Config=();
    open spec fn outside(a:())->(){()}
    open spec fn config(&self)->(){()}
    open spec fn rule(c:())->game::Host<mixed::View,mixed::Move<()>>{
        |_,_|mixed::Move::At(mixed::Action::Submit(0,true,4))
    }
    fn select(&self,_past:&[mixed::Past],_signal:&[u8])->(out:mixed::Move<()>){
        mixed::Move::At(mixed::Action::Submit(0,true,4))
    }
}

pub enum Stage { StartStopped, GrantRefused, MissingEndpoint, Cap(u32), NotDue, Issued }
pub type Trace<'p,'a,'b,C,G,R,X,F>=raw::Record<'p,'a,C,G,R,X,F,Deferred<'b>,(),()>;
pub struct End<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool> {
    pub app:App<'p,'b,C,G,R,Selected<'a,X,F>>,pub start:Start,pub stage:Stage,
    pub origin:Ghost<Option<Origin<2>>>,pub issued:Option<(mixed::Issued<(),()>,mixed::Status)>,
    pub trace:Ghost<Option<Trace<'p,'a,'b,C,G,R,X,F>>>,
}

/// Publicly score just the bytes returned by this command.
pub open spec fn returned_in_range(bytes:Seq<u8>)->bool {
    bytes.len()==4 && 26<=offer::word(bytes,0)<=314
}
pub proof fn range_encoding(bytes:Seq<u8>)
    ensures returned_in_range(bytes)==(exists|body:u32|body<=288 && bytes==#[trigger] ip::prefix(body,4)),
{
    if returned_in_range(bytes) {
        let n=offer::word(bytes,0) as u32;
        let body=(n-26) as u32;
        offer::canonical_word(bytes,n);
        assert(bytes =~= ip::prefix(body,4));
    } else if exists|body:u32|body<=288 && bytes==#[trigger] ip::prefix(body,4) {
        let body=choose|body:u32|body<=288 && bytes==#[trigger] ip::prefix(body,4);
        let n=(26+body) as u32;
        decode(n);
        assert(bytes =~= offer::word_bytes(n));
    }
}
pub open spec fn vote(issued:Option<(mixed::Issued<(),()>,mixed::Status)>)->bool {
    match issued {
        Some((_,mixed::Status::Returned(mixed::Return::Bytes(b),_)))=>
            returned_in_range(b@),
        _=>false,
    }
}
pub fn public_test(issued:&Option<(mixed::Issued<(),()>,mixed::Status)>)->(accept:bool)
    ensures accept==vote(*issued),
{
    if let Some((_,mixed::Status::Returned(mixed::Return::Bytes(b),_)))=issued {
        if b.len()==4 {let n=offer::read_word(b,0);return 26<=n && n<=314;}
    }
    false
}
proof fn decode(n:u32)
    ensures offer::word(offer::word_bytes(n),0)==n,
{
    assert(n==((n>>24) as u8 as u32)*16777216u32+((n>>16) as u8 as u32)*65536u32+
        ((n>>8) as u8 as u32)*256u32+(n as u8 as u32)) by(bit_vector);
}

pub fn run<'p,'a,'b,C:Primitives,G:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool,S:Source>(
    game:G,route:R,handler:Selected<'a,X,F>,checker:C,policy:Policy<'p>,nonce:[u8;32],source:S,
)->(out:End<'p,'a,'b,C,G,R,X,F>)
    requires game.sent().len()==0,route.configured(),handler.ready(),crate::budget::table_bound(),
    ensures out.app.valid(),out.origin@.is_some()==(out.start matches Start::Request(_,PromptResult::Ready,real::Outcome::Published)),
        (out.stage is StartStopped)==out.origin@.is_none(),
        !(out.stage is Issued) ==> (out.issued.is_none() && out.trace@.is_none()),
        (out.stage is Issued)==out.trace@.is_some(), !(out.stage is MissingEndpoint),
        out.trace@.is_some()==(out.issued matches Some((_,mixed::Status::Returned(..)))),
        out.stage matches Stage::Cap(n) ==> n!=61440,
        out.stage is NotDue ==> ({
            let w=out.app.seats()[0].account()->Active_0;
            &&& out.origin@.is_some() && w.order()==out.origin@.unwrap().order && w.order().ep().response==61440
            &&& w.grant()==Some(out.app.log()) && w.attempted_response()
        }),
        vote(out.issued)==(out.trace@ matches Some(e) && (raw::raw_length(e,0) matches Some(n) && 26<=n<=314)),
        out.trace@ matches Some(e) ==> ({
            let o=out.origin@.unwrap();let held=e.key.0.0.pending(0).unwrap();let row=e.row();
            &&& out.issued.unwrap().1 matches mixed::Status::Returned(r,b) && row.public.1==mixed::value(r)
                && b==e.result.0.1.rows().last().reply.is_some()
            &&& out.origin@.is_some() && out.stage is Issued
            &&& out.start matches Start::Request(ctx,_,_) && ctx==o.order.ep().context
            &&& o.read.ordinal==0 && o.read.socket==0 && o.read.cut.tokens<=2 && o.order.ep().response==61440
            &&& e.key.0.0.pending(0).is_some() && e.key.0.0.seats()[0].account()->Active_0.order()==o.order
            &&& held.valid(o.order.request(),61440) && held.bytes().skip(10).len()<=288
            &&& row.signal==seq![4u8] && row.public.0==mixed::Action::Submit(0,true,4)
            &&& e.key.1.1.is_none() && e.result.0.0==out.app
            &&& match raw::raw_length(e,0) {
                Some(n)=>26<=n<=314 && n==held.bytes().len()+16 && row.public.1==mixed::Value::Bytes(ip::prefix((n-26) as u32,4)),
                None=>row.public.1==mixed::Value::Bytes(Seq::empty()),
            }
        }),
{
    let (mut app,start,Ghost(origin))=fresh_request::begin(game,route,handler,checker,policy,nonce,source);
    let mut issued=None;
    let mut trace=Ghost(None);
    let stage=match start {
        Start::Request(ctx,PromptResult::Ready,real::Outcome::Published)=>{
            let ghost o=origin.unwrap();
            if !fresh_request::grant(&mut app,ctx,Ghost(o)) {Stage::GrantRefused}
            else {
                proof {app.active_order_handshake(0);}
                match app.checked_receipt_socket(0) {
                    None=>Stage::MissingEndpoint,
                    Some((ep,_,_)) if ep.response!=61440=>Stage::Cap(ep.response),
                    Some((ep,_,_))=>{
                        proof {
                            assert(o.order.ep().attempt==ep.attempt);
                            assert(o.order.ep().response==ep.response);
                        }
                        let env=Read;let mut driver=mixed::Driver::new(HeaderHost);
                        let mut journal=real::response_cut_observer::Journal::new();
                        let mut deadlines=real::Deadlines::new();
                        match retained_publication::recorded(&env,&mut driver,&mut app,&mut journal,&mut deadlines,0,Ghost(o)) {
                            None=>Stage::NotDue,
                            Some((result,record))=>{issued=result;trace=record;Stage::Issued}
                        }
                    },
                }
            }
        },
        _=>Stage::StartStopped,
    };
    proof {
        if let Some(e)=trace@ {
            if let Some(n)=raw::raw_length(e,0) {
                decode(n as u32);
                assert(ip::prefix((n-26) as u32,4) =~= offer::word_bytes(n as u32));
            }
        }
    }
    End{app,start,stage,origin:Ghost(origin),issued,trace}
}
}
