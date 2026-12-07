pub mod physical_schedule {
use super::*;
use application_prefix::Word;
use literal_observation::{self as ob,Full,State};
use observer::{Row,Route,focus,observed,passive};
use stopped_public_observer::{Cut,Rule};
verus! {
pub open spec fn word(rows:Seq<Row>,owner:Route)->Word<Full> {focus(observed(rows),owner)}
pub open spec fn recovered(rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>)->Option<Cut<Full>> {
    match observer::scan(observer::labels(rows),passive(r,prior,owner)) {
        None=>None,
        Some(c)=>Some(if prior.done(){prior}else{
            Cut{seen:prior.seen+focus(c.seen,owner),by_rule:c.done(),terminal:false}
        })
    }
}
proof fn flags(rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>)
    ensures ({let c=ob::literal((),r,prior,word(rows,owner));
        c.terminal==prior.terminal && (prior.done() ==> c==prior)}),
    decreases rows.len(),
{
    if rows.len()>0{
        let p=rows.drop_last();flags(p,owner,r,prior);
        let h=observed(rows);
        assert(h.drop_last() =~= observed(p));
        assert(h.last().token==rows.last().event);
        match observer::selected(rows.last().event,owner){
            None=>{},
            Some(item)=>{
                assert(!item.terminal);
                assert(word(rows,owner).drop_last() =~= word(p,owner));
            }
        }
    }else{assert(word(rows,owner).len()==0);}
}
pub proof fn read_only(rows:Seq<Row>,owner:Route,r:Rule<(),Full>,prior:Cut<Full>)
    requires observer::valid(rows),
    ensures recovered(rows,owner,r,prior)==Some(ob::literal((),r,prior,word(rows,owner))),
{
    observer::original_stop(rows,owner,r,prior);flags(rows,owner,r,prior);
}
pub open spec fn votes<T>(law:Law<T>,rows:spec_fn(T)->Seq<Row>,owner:Route,r:Rule<(),Full>,
    prior:Cut<Full>,test:spec_fn(State)->bool)->nat {
    stopped_public_law::yes(law,|a:T|match recovered(rows(a),owner,r,prior){
        None=>false, Some(c)=>test(State{cut:c,missing:false})
    })
}
pub proof fn realized<T>(l:Law<T>,rows:spec_fn(T)->Seq<Row>,owner:Route,r:Rule<(),Full>,
    prior:Cut<Full>,test:spec_fn(State)->bool)
    requires forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 ==> observer::valid(rows(l[i].0)),
    ensures votes(l,rows,owner,r,prior,test)==ob::accepts(l,|a:T|word(rows(a),owner),r,prior,test),
    decreases l.len(),
{
    if l.len()>0 {
        let p=l.drop_last();let (a,w)=l.last();assert(l[l.len()-1]==(a,w));
        assert forall|i:int|0<=i<p.len() && (#[trigger]p[i]).1>0 implies observer::valid(rows(p[i].0)) by{assert(p[i]==l[i]);}
        realized(p,rows,owner,r,prior,test);
        if w>0 {read_only(rows(a),owner,r,prior);}
        schedule_loss::add_vote(l,|x:T|match recovered(rows(x),owner,r,prior) {
            None=>false,Some(c)=>test(State{cut:c,missing:false})
        });
        schedule_loss::add_vote(l,|x:T|ob::native_vote(r,prior,test,word(rows(x),owner)));
    }
}
}
}
