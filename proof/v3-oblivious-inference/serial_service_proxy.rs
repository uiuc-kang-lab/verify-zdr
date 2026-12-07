//! Prefixes of the enrolled, single-threaded inner service frame relay.
use super::*;
use vstd::prelude::*;
verus! {
pub open spec fn route(offer:nat)->Seq<nat> {seq![36nat,4+offer,52,52,1085,50,36]}
pub open spec fn side(i:int)->Endpoint {if i%2==0 {Endpoint::Caller} else {Endpoint::Guest}}
pub open spec fn schedule(widths:Seq<nat>)->Seq<Event> decreases widths.len() {
    if widths.len()==0 {seq![]} else {
        schedule(widths.drop_last())+public(widths.last(),side(widths.len()-1))
    }
}
pub proof fn length(widths:Seq<nat>)
    ensures schedule(widths).len()==2*sum(widths),
    decreases widths.len(),
{if widths.len()>0 {length(widths.drop_last());}}
pub proof fn service(offer:nat)
    requires 177<=offer<=12438,
    ensures schedule(route(offer)).len()+2==2632+2*offer,
{
    length(route(offer));reveal_with_fuel(sum,8);
}
pub open spec fn link(f:Flight,w:Seq<nat>,i:int)->bool {
    f.source==side(i) && f.wire.len()==w[i]
}
pub proof fn finished(rows:Seq<Flight>,w:Seq<nat>)
    requires rows.len()==w.len(),
        forall|i:int| 0<=i<rows.len() ==> complete(#[trigger] rows[i]) && link(rows[i],w,i),
    ensures actual(rows).map(|_:int,c:Call|project(c))==schedule(w),
    decreases rows.len(),
{
    preceding(rows);
    if rows.len()>0 {
        let pre=rows.drop_last();let widths=w.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies complete(#[trigger] pre[i]) && link(pre[i],widths,i) by {
            assert(pre[i]==rows[i] && widths[i]==w[i]);
        }
        finished(pre,widths);preceding(pre);
        assert(rows.last()==rows[rows.len()-1] && w.last()==w[w.len()-1]);
    }
}
pub proof fn extended(w:Seq<nat>,k:int)
    requires 0<=k<=w.len(),
    ensures schedule(w.take(k)).len()<=schedule(w).len(),
        schedule(w.take(k))==schedule(w).take(schedule(w.take(k)).len() as int),
    decreases w.len()-k,
{
    if k<w.len() {
        assert(w.take(k) =~= w.drop_last().take(k));
        extended(w.drop_last(),k);
        assert forall|j:int| 0<=j<schedule(w.take(k)).len() implies
            #[trigger] schedule(w.take(k))[j]==schedule(w)[j] by {
            assert(schedule(w.drop_last()).take(schedule(w.take(k)).len() as int)[j]==schedule(w.drop_last())[j]);
        }
        assert(schedule(w.take(k)) =~= schedule(w).take(schedule(w.take(k)).len() as int));
    } else {assert(w.take(k) =~= w);}
}
pub proof fn stopped(w:Seq<nat>,done:Seq<Flight>,f:Flight)
    requires done.len()<w.len(),
        forall|i:int| 0<=i<done.len() ==> complete(#[trigger] done[i]) && link(done[i],w,i),
        link(f,w,done.len() as int),frame(f.wire,f.source,f.read,f.sent),
    ensures ({
        let calls=actual(done)+f.read+f.sent;
        &&& calls.len()<=schedule(w).len()
        &&& calls.map(|_:int,c:Call|project(c))==schedule(w).take(calls.len() as int)
    }),
{
    let k=done.len() as int;let before=w.take(k);let through=w.take(k+1);
    assert forall|i:int| 0<=i<done.len() implies complete(#[trigger] done[i]) && link(done[i],before,i) by {
        assert(before[i]==w[i]);
    }
    finished(done,before);prefix(f.wire,f.source,f.read,f.sent);
    assert(through.drop_last() =~= before);
    assert(through.last()==w[k]);
    extended(w,k+1);
    let tail=f.read+f.sent;let calls=actual(done)+tail;
    assert(schedule(through)==schedule(before)+public(w[k],side(k)));
    assert(tail.len()<=2*w[k]);
    assert(calls.len()<=schedule(through).len()<=schedule(w).len());
    assert forall|i:int| 0<=i<calls.len() implies project(#[trigger] calls[i])==schedule(w)[i] by {
        assert(schedule(through)[i]==schedule(w)[i]);
        if i<actual(done).len() {
            assert(calls[i]==actual(done)[i]);
            assert(actual(done).map(|_:int,c:Call|project(c))[i]==project(actual(done)[i]));
        } else {
            let j=i-actual(done).len();assert(calls[i]==tail[j]);
            assert(public(w[k],side(k))[j]==event(side(k),w[k],j));
        }
    }
    assert((actual(done)+f.read+f.sent) =~= calls);
    assert(calls.map(|_:int,c:Call|project(c)) =~= schedule(w).take(calls.len() as int));
}

// Ordered relative PCs in the enrolled native service transfer.
pub open spec fn entry_pcs()->Seq<nat> {
    seq![0x1000nat,0x1001nat,0x1003nat,0x1005nat,0x1007nat,0x1009nat,0x100dnat,0x1010nat,0x1013nat,0x1016nat,0x1019nat,0x101fnat,0x1024nat,0x1026nat,0x102anat,0x102fnat,0x1034nat,0x1037nat,0x103cnat,0x103fnat,0x1042nat,0x1045nat]
}
pub open spec fn byte_pcs()->Seq<nat> {
    seq![0x1047nat,0x104cnat,0x104fnat,0x1054nat,0x1057nat,0x1059nat,0x105dnat,0x105fnat,0x1062nat,0x1065nat,0x1068nat,0x106dnat,0x1070nat,0x1073nat,0x1076nat,0x1078nat,0x107cnat,0x107enat,0x1081nat,0x1084nat]
}
pub open spec fn leave_pcs()->Seq<nat> {
    seq![0x1086nat,0x1088nat,0x108cnat,0x108enat,0x1090nat,0x1092nat,0x1094nat,0x1095nat]
}
pub open spec fn iterations(n:nat)->Seq<nat> decreases n {
    if n==0 {seq![]} else {iterations((n-1) as nat)+byte_pcs()}
}
pub open spec fn instructions(n:nat)->Seq<nat> {entry_pcs()+iterations(n)+leave_pcs()}
pub proof fn split_loop(n:nat,k:nat)
    requires k<=n,
    ensures iterations(n).len()==20*n,
        iterations(n)==iterations(k)+iterations((n-k) as nat),
    decreases n,
{
    if n>0 {
        if k<n {
            split_loop((n-1) as nat,k);
            assert(n-k>0);
            assert(iterations(n) =~= iterations(k)+iterations((n-k) as nat));
        } else {split_loop((n-1) as nat,(n-1) as nat);}
    }
}
// Any stop after entering the loop determines how many iterations finished and
// the executed PC prefix of the next iteration, including either syscall site.
pub proof fn native_cut(n:nat,cut:nat)
    requires 22<=cut<22+20*n,
    ensures ({
        let q=(cut-22) as nat / 20;let r=(cut-22) as nat % 20;
        &&& q<n
        &&& instructions(n).take(cut as int)==entry_pcs()+iterations(q)+byte_pcs().take(r as int)
        &&& instructions(n).len()==30+20*n
    }),
{
    let q=(cut-22) as nat / 20;let r=(cut-22) as nat % 20;
    assert(cut==22+20*q+r) by(nonlinear_arith)
        requires cut>=22, (cut-22) as nat==20*q+r;
    split_loop(n,q+1);split_loop(q,q);
    assert(iterations(q+1)==iterations(q)+byte_pcs());
    assert(instructions(n).take(cut as int) =~= entry_pcs()+iterations(q)+byte_pcs().take(r as int));
}
pub open spec fn frame_cost(width:nat)->nat {
    instructions(4).len()+instructions((width-4) as nat).len()+instructions(width).len()
}
pub open spec fn relay_cost(w:Seq<nat>)->nat decreases w.len() {
    if w.len()==0 {0} else {relay_cost(w.drop_last())+frame_cost(w.last())}
}
pub proof fn native_sum(w:Seq<nat>)
    requires forall|i:int| 0<=i<w.len() ==> #[trigger] w[i]>=4,
    ensures relay_cost(w)==90*w.len()+40*sum(w),
    decreases w.len(),
{
    if w.len()>0 {
        let pre=w.drop_last();let width=w.last();
        assert(width==w[w.len()-1]);
        assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]>=4 by {assert(pre[i]==w[i]);}
        native_sum(pre);split_loop(4,0);split_loop((width-4) as nat,0);split_loop(width,0);
    }
}
pub proof fn native_session(offer:nat)
    requires 177<=offer<=12438,
    ensures relay_cost(route(offer))==53230+40*offer,
{
    let w=route(offer);
    assert forall|i:int| 0<=i<w.len() implies #[trigger] w[i]>=4 by {
        assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5 || i==6);
    }
    native_sum(w);reveal_with_fuel(sum,8);
}
// The first failing poll or transfer ends this helper. The nonpositive
// kernel return is public grant information. Zero takes the synthetic errno path.
pub open spec fn failure_pcs(io:bool,zero:bool)->Seq<nat> {
    let branch=if io {seq![0x10a2nat,0x10a5nat]} else {seq![0x1096nat,0x1099nat]};
    let errno=if !zero {seq![]} else if io {seq![0x10a7nat,0x10acnat]} else {seq![0x109bnat,0x10a0nat]};
    branch+errno+leave_pcs().skip(1)
}
pub open spec fn failed(done:nat,io:bool,zero:bool)->Seq<nat> {
    entry_pcs()+iterations(done)+byte_pcs().take(if io {17} else {7})+failure_pcs(io,zero)
}
pub proof fn failure(n:nat,done:nat,io:bool,zero:bool)
    requires done<n,
    ensures ({
        let common=22+20*done+if io {17int} else {7int};
        &&& failed(done,io,zero).take(common)==instructions(n).take(common)
        &&& failed(done,io,zero).len()==common+9+if zero {2int} else {0int}
    }),
{
    split_loop(n,done+1);split_loop(done,done);
    let hit=if io {17int} else {7int};let common=22+20*done+hit;
    assert(failed(done,io,zero).take(common) =~= entry_pcs()+iterations(done)+byte_pcs().take(hit));
    assert(instructions(n).take(common) =~= entry_pcs()+iterations(done)+byte_pcs().take(hit));
}
pub proof fn split_transfer(n:nat,k:nat)
    requires k<=n,
    ensures instructions(k).len()+instructions((n-k) as nat).len()==instructions(n).len()+30,
{
    split_loop(n,k);split_loop(k,0);split_loop((n-k) as nat,0);
}
pub proof fn outer_session(offer:nat,marked:bool)
    requires 177<=offer<=12438,
    ensures ({
        let w=super::widths(offer);
        let split_request=instructions((w[4]-1) as nat).len()+instructions(1).len();
        let split_header=instructions(1).len()+instructions(3).len();
        let extra=if marked {split_request+split_header-instructions(w[4]).len()-instructions(4).len()} else {0int};
        relay_cost(w)+extra==672110+40*offer+if marked {60int} else {0int}
    }),
{
    let w=super::widths(offer);
    assert forall|i:int| 0<=i<w.len() implies #[trigger] w[i]>=4 by {
        assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5 || i==6);
    }
    native_sum(w);reveal_with_fuel(sum,8);
    split_transfer(w[4],(w[4]-1) as nat);split_transfer(4,1);
}
// Cumulative outer-helper retirements immediately before the last request
// transfer syscall, and immediately after the first response transfer syscall.
pub open spec fn before_final_helper(offer:nat)->nat {
    let w=super::widths(offer);
    relay_cost(w.take(4))+instructions(4).len()+instructions((w[4]-4) as nat).len()
        +instructions((w[4]-1) as nat).len()
}
pub proof fn outer_receipt(offer:nat,e:crate::receipt_time_profile::signed::Events,
    count:spec_fn(nat)->nat,send_enter:nat,last_request:nat,header:nat,read_return:nat)
    requires
        177<=offer<=12438,crate::receipt_time_profile::signed::accepted(e),
        crate::receipt_time_profile::signed::nondecreasing(count),
        send_enter<=last_request<=e.request_open,e.issued<=header<=read_return,
        count(send_enter)==before_final_helper(offer)+entry_pcs().len()+byte_pcs().take(14).len(),
        count(read_return)==before_final_helper(offer)+instructions(1).len()+entry_pcs().len()+byte_pcs().take(15).len(),
    ensures
        byte_pcs()[14]==0x1076,
        12546+40*offer<=count(e.copy)<=count(e.qualified)<=12597+40*offer,
{
    let w=super::widths(offer);let pre=w.take(4);
    assert(pre =~= seq![36nat,4+offer,52,52]);
    assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]>=4 by {
        assert(i==0 || i==1 || i==2 || i==3);
    }
    native_sum(pre);reveal_with_fuel(sum,5);
    split_loop(4,0);split_loop(154,0);split_loop(157,0);split_loop(1,0);
    crate::receipt_time_profile::signed::at_cut(e,e.copy);
}
// Rebase at the four completed public flights. Their variable offer cost
// cancels at every qualified receipt and at ordinary full completion.
pub proof fn late_outer_receipt(offer:nat,e:crate::receipt_time_profile::signed::Events,
    count:spec_fn(nat)->nat,opening:nat,send_enter:nat,last_request:nat,header:nat,read_return:nat)
    requires
        177<=offer<=12438,crate::receipt_time_profile::signed::accepted(e),
        crate::receipt_time_profile::signed::nondecreasing(count),
        opening<=send_enter<=last_request<=e.request_open,e.issued<=header<=read_return,
        count(opening)==relay_cost(super::widths(offer).take(4)),
        count(send_enter)==before_final_helper(offer)+entry_pcs().len()+byte_pcs().take(14).len(),
        count(read_return)==before_final_helper(offer)+instructions(1).len()+entry_pcs().len()+byte_pcs().take(15).len(),
    ensures
        6426<=count(e.copy)-count(opening)<=count(e.qualified)-count(opening)<=6477,
        relay_cost(super::widths(offer))+60-count(opening)==666050,
{
    let w=super::widths(offer);let pre=w.take(4);
    assert(pre =~= seq![36nat,4+offer,52,52]);
    assert forall|i:int| 0<=i<pre.len() implies #[trigger] pre[i]>=4 by {
        assert(i==0 || i==1 || i==2 || i==3);
    }
    native_sum(pre);reveal_with_fuel(sum,5);
    outer_receipt(offer,e,count,send_enter,last_request,header,read_return);
    outer_session(offer,true);split_transfer(w[4],(w[4]-1) as nat);split_transfer(4,1);
}

}
