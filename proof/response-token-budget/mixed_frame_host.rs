//! Stock length-prefixed response reads and a second socket's receipt writer.
use crate::mixed_sizing::{Action, Lane, MixedHost, Move, Past, Return};
#[cfg(verus_keep_ghost)]
use crate::mixed_sizing::{Value, View as EventView, visible};
#[cfg(verus_keep_ghost)]
use joint_environment as game;
use vstd::prelude::*;

verus! {

pub struct FrameReader;

pub open spec fn length(hi:Seq<u8>,lo:Seq<u8>)->Option<usize> {
    if hi!=seq![0u8,0u8] || lo.len()!=2 {None} else {
        let n=256*lo[0] as nat+lo[1] as nat;
        if 26<=n<=61466 {Some(n as usize)} else {None}
    }
}

pub open spec fn body_read(h:game::HostHistory<EventView>)->Move<()> {
    if h.len()<3 || h[0].1.0!=Action::Submit(0,true,2) || h[2].1.0!=Action::Progress(0,Lane::Response,2) {
        Move::Other(())
    } else {
        match (h[0].1.1,h[2].1.1) {
            (Value::Bytes(hi),Value::Bytes(lo))=>match length(hi,lo) {
                Some(n)=>Move::At(Action::Progress(0,Lane::Response,n)),None=>Move::Other(()),
            },
            _=>Move::Other(()),
        }
    }
}

fn from_header(h:&[Past])->(out:Move<()>)
    ensures out==body_read(visible(h@)),
{
    if h.len()<3 || !matches!(h[0].action, Action::Submit(0,true,2)) ||
            !matches!(h[2].action,Action::Progress(0,Lane::Response,2)) {
        return Move::Other(());
    }
    if let (Return::Bytes(hi),Return::Bytes(lo))=(&h[0].returned,&h[2].returned) {
        if hi.len()==2 && hi[0]==0 && hi[1]==0 && lo.len()==2 {
            assert(hi@ =~= seq![0u8,0u8]);
            let n=256*(lo[0] as usize)+lo[1] as usize;
            if 26<=n && n<=61466 {return Move::At(Action::Progress(0,Lane::Response,n));}
        } else {assert(hi@ != seq![0u8,0u8] || lo@.len()!=2);}
    }
    Move::Other(())
}

pub open spec fn select_op(h:game::HostHistory<EventView>,signal:Seq<u8>)->Move<()> {
    if signal.len()!=1 {Move::Other(())} else {match signal[0] {
        0=>Move::At(Action::Submit(0,true,2)),
        1=>Move::At(Action::Returned(0,Lane::Response,true)),
        2=>Move::At(Action::Progress(0,Lane::Response,2)),
        3=>body_read(h),
        4=>Move::At(Action::Progress(1,Lane::Receipt,4)),
        5=>Move::At(Action::Returned(1,Lane::Receipt,true)),
        6=>Move::At(Action::Progress(1,Lane::Receipt,32)),
        _=>Move::Other(()),
    }}
}

impl MixedHost for FrameReader {
    type A=();
    type AView=();
    type Config=();
    closed spec fn config(&self)->() {()}
    open spec fn outside(_:())->() {()}
    open spec fn rule(_:())->game::Host<EventView,Move<()>> {
        |h:game::HostHistory<EventView>,s:Seq<u8>| select_op(h,s)
    }
    fn select(&self,past:&[Past],signal:&[u8])->(out:Move<()>) {
        if signal.len()!=1 {return Move::Other(());}
        match signal[0] {
            0=>Move::At(Action::Submit(0,true,2)),
            1=>Move::At(Action::Returned(0,Lane::Response,true)),
            2=>Move::At(Action::Progress(0,Lane::Response,2)),
            3=>from_header(past),
            4=>Move::At(Action::Progress(1,Lane::Receipt,4)),
            5=>Move::At(Action::Returned(1,Lane::Receipt,true)),
            6=>Move::At(Action::Progress(1,Lane::Receipt,32)),
            _=>Move::Other(()),
        }
    }
}
}
