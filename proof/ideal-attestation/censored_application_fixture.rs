pub mod censored_example {
use super::*;
use censored_application::{self as ca,Cell,Partial,Evidence,Outcome};
use closed_public_application::guarantee;
use measured_history_overlap as cells;
verus! {
pub enum Record{Closed,StopA,StopB,PrefixOnly}
pub type Stop=Partial<u8,(),Seq<u8>>;
pub type Mark=Cell<u8,(),Seq<u8>>;
pub open spec fn stopped(second:u8)->Stop{
    Partial{completed_prefix:seq![9u8],completed_suffix:Seq::empty(),observed:seq![1u8,second]}
}
pub open spec fn read(r:Record)->Evidence<u8,(),Seq<u8>>{
    match r{
        Record::Closed=>Evidence::Terminal(Outcome::Complete((seq![9u8],Seq::empty()))),
        Record::StopA=>Evidence::Terminal(Outcome::Interrupted(stopped(5))),
        Record::StopB=>Evidence::Terminal(Outcome::Interrupted(stopped(6))),
        Record::PrefixOnly=>Evidence::OnlyPrefix(stopped(5))
    }
}
// The PrefixOnly entry later completes. Its evidence still contains only the earlier
// incomplete snapshot, so it cannot claim either terminal class.
pub open spec fn final_record(r:Record)->Outcome<u8,(),Seq<u8>>{
    match r{
        Record::Closed=>Outcome::Complete((seq![9u8],Seq::empty())),
        Record::StopA=>Outcome::Interrupted(stopped(5)),
        Record::StopB=>Outcome::Interrupted(stopped(6)),
        Record::PrefixOnly=>Outcome::Complete((seq![9u8,8u8],Seq::empty())),
    }
}
pub open spec fn did_stop(r:Record)->bool{final_record(r) is Interrupted}
pub open spec fn actual(r:Record)->bool{r is Closed || r is StopA}
pub open spec fn gate()->cells::Select<u8>{|h:Seq<u8>|h.len()>1}
pub open spec fn completed()->spec_fn(Seq<u8>,History<()>)->bool{|h:Seq<u8>,_:History<()>|h==seq![9u8]}
pub open spec fn halt()->spec_fn(Stop)->bool{|p:Stop|p.observed.len()==2 && p.observed[1]==5}
pub open spec fn tag(admit:bool)->ca::Tag<Record,Mark>{|r:Record|ca::terminal_tag(read(r),gate(),admit)}
pub open spec fn left()->Law<Record>{seq![(Record::Closed,4nat),(Record::StopA,3nat),(Record::PrefixOnly,3nat)]}
pub open spec fn right()->Law<Record>{seq![(Record::Closed,3nat),(Record::StopA,2nat),(Record::StopB,5nat)]}
pub open spec fn done_key()->Seq<Mark>{seq![Cell::Closed(seq![9u8])]}
pub open spec fn stop_key()->Seq<Mark>{seq![Cell::Stopped(stopped(5))]}
pub open spec fn claims(admit:bool)->ca::Lower<Mark>{
    seq![(done_key(),2nat,3nat),(stop_key(),if admit{3nat}else{0nat},if admit{2nat}else{0nat})]
}
proof fn three<X>(x:X,y:X,z:X,a:nat,b:nat,c:nat,f:spec_fn(X)->nat)
    ensures ({let xs=seq![(x,a),(y,b),(z,c)];
        &&& weight(xs)==a+b+c && expectation(xs,f)==a*f(x)+b*f(y)+c*f(z)
    }),
{
    let one=seq![(x,a)];let two=seq![(x,a),(y,b)];let all=seq![(x,a),(y,b),(z,c)];
    assert(all.last()==(z,c) && two.last()==(y,b) && one.last()==(x,a));
    assert(all.drop_last() =~= two);assert(two.drop_last() =~= one);assert(one.drop_last().len()==0);
    reveal_with_fuel(weight,4);reveal_with_fuel(expectation,4);
}
proof fn accounting<X,K>(rows:Law<X>,x:X,y:X,z:X,a:nat,b:nat,c:nat,rd:ca::Tag<X,K>,k:Seq<K>)
    requires rows==seq![(x,a),(y,b),(z,c)],
    ensures ({let f=|x:X|if rd(x)==Some(k){1nat}else{0nat};
        cells::count(ca::rows_in_cells(rows,rd),k)==a*f(x)+b*f(y)+c*f(z)}),
{
    ca::certified_count(rows,rd,k);three(x,y,z,a,b,c,|x:X|if rd(x)==Some(k){1nat}else{0nat});
}
pub proof fn ten_tickets(admit:bool)
    ensures ({
        let c=claims(admit);let v=|r:Record|actual(r);
        &&& weight(left())==10 && weight(right())==10 && ca::accepted(left(),v)==7 && ca::accepted(right(),v)==5
        &&& weight(left().drop_last())==7 && weight(right().drop_last())==5
        &&& ca::accepted(left(),|s:Record|did_stop(s))==3 && ca::accepted(right(),|s:Record|did_stop(s))==7
        &&& forall|s:Record|#[trigger]actual(s)==ca::ballot(final_record(s),completed(),halt())
        &&& ca::common(c)==if admit{4nat}else{2nat}
        &&& guarantee(ca::accepted(left(),v),ca::accepted(right(),v),10,10,ca::common(c),1)
        &&& tag(admit)(Record::PrefixOnly).is_none() && tag(admit)(Record::StopA).is_some()==admit
    }),
{
    let x=Record::Closed;let y=Record::StopA;let z=Record::PrefixOnly;let u=Record::StopB;
    let c=claims(admit);let first=done_key();let second=stop_key();let third=seq![Cell::Stopped(stopped(6))];
    assert(first.len()==1 && second.len()==1 && third.len()==1);
    assert(first[0]==Cell::Closed(seq![9u8]) && second[0]==Cell::Stopped(stopped(5)) && third[0]==Cell::Stopped(stopped(6)));
    assert(stopped(5).observed[1]==5 && stopped(6).observed[1]==6);
    assert(stopped(5)!=stopped(6));assert(first!=second && first!=third && second!=third);
    assert(tag(admit)(x)==Some(first) && tag(admit)(y)==if admit{Some(second)}else{None});
    assert(tag(admit)(z)==None && tag(admit)(u)==if admit{Some(third)}else{None});
    let rd=tag(admit);let l=left();let r=right();
    assert forall|s:Record|#[trigger]actual(s)==ca::ballot(final_record(s),completed(),halt()) by{
        assert(seq![9u8].len()==1 && seq![9u8,8u8].len()==2);
        match s{Record::Closed=>{},Record::StopA=>{},Record::StopB=>{},Record::PrefixOnly=>{}}
    }
    let stop=|s:Record|if did_stop(s){1nat}else{0nat};
    three(x,y,z,4,3,3,stop);three(x,y,u,3,2,5,stop);
    accounting(l,x,y,z,4,3,3,rd,first);accounting(r,x,y,u,3,2,5,rd,first);
    accounting(l,x,y,z,4,3,3,rd,second);accounting(r,x,y,u,3,2,5,rd,second);
    assert(cells::count(ca::rows_in_cells(l,rd),first)==4 && cells::count(ca::rows_in_cells(r,rd),first)==3);
    assert(cells::count(ca::rows_in_cells(l,rd),second)==if admit{3nat}else{0nat});
    assert(cells::count(ca::rows_in_cells(r,rd),second)==if admit{2nat}else{0nat});
    assert(c.len()==2 && c[0]==(first,2nat,3nat) && c[1].0==second);
    assert forall|i:int|0<=i<c.len() implies ({
        let(k,a,b)=#[trigger]c[i];a<=cells::count(ca::rows_in_cells(l,rd),k) && b<=cells::count(ca::rows_in_cells(r,rd),k)
    }) by{if i!=0{assert(i==1);}}
    assert(ca::keys(c).no_duplicates()) by{
        assert forall|i:int,j:int|0<=i<j<ca::keys(c).len() implies (#[trigger]ca::keys(c)[i])!=(#[trigger]ca::keys(c)[j]) by{assert(i==0 && j==1);}
    }
    let voter=|s:Record|actual(s);let f=|s:Record|if voter(s){1nat}else{0nat};
    three(x,y,z,4,3,3,f);three(x,y,u,3,2,5,f);
    assert forall|s:Record|match #[trigger]read(s){Evidence::Terminal(o)=>actual(s)==ca::ballot(o,completed(),halt()),_=>true} by{
        match s{Record::Closed=>{},Record::StopA=>{},Record::StopB=>{},Record::PrefixOnly=>{}}
    }
    assert(ca::truthful(l,|s:Record|read(s),voter,completed(),halt()));
    assert(ca::truthful(r,|s:Record|read(s),voter,completed(),halt()));
    let get=|s:Record|read(s);
    let proof_cell=ca::public_tag(get,gate(),admit);
    assert(proof_cell =~= rd);
    assert(ca::bounds(l,rd,c,true)) by{
        assert forall|i:int|0<=i<c.len() implies ({let(k,a,b)=#[trigger]c[i];(if true{a}else{b})<=cells::count(ca::rows_in_cells(l,rd),k)}) by{
            assert(c[i].1<=cells::count(ca::rows_in_cells(l,rd),c[i].0));}
    }
    assert(ca::bounds(r,rd,c,false)) by{
        assert forall|i:int|0<=i<c.len() implies ({let(k,a,b)=#[trigger]c[i];(if false{a}else{b})<=cells::count(ca::rows_in_cells(r,rd),k)}) by{
            assert(c[i].2<=cells::count(ca::rows_in_cells(r,rd),c[i].0));}
    }
    ca::native(l,r,get,get,voter,voter,gate(),completed(),halt(),admit,c,10);
    let ls=l.drop_last();let rs=r.drop_last();let lu=seq![(z,3nat)];let ru=seq![(u,5nat)];
    assert(l.last()==(z,3nat) && r.last()==(u,5nat) && lu.last()==(z,3nat) && ru.last()==(u,5nat));
    assert(lu.drop_last().len()==0 && ru.drop_last().len()==0);reveal_with_fuel(weight,2);
    assert(weight(ls)==7 && weight(rs)==5);assert(ls+lu =~= l);assert(rs+ru =~= r);
    assert forall|i:int|0<=i<c.len() implies ({
        let (k,a,b)=#[trigger]c[i];a<=cells::count(ca::rows_in_cells(ls,rd),k) && b<=cells::count(ca::rows_in_cells(rs,rd),k)
    }) by{
        let k=c[i].0;if i==0{assert(k==first);}else{assert(i==1 && k==second);}
        let f=|s:Record|if rd(s)==Some(k){1nat}else{0nat};assert(f(z)==0 && f(u)==0);
        ca::certified_count(l,rd,k);ca::certified_count(r,rd,k);ca::certified_count(ls,rd,k);ca::certified_count(rs,rd,k);
        assert(expectation(l,f)==expectation(ls,f)+3*f(z));assert(expectation(r,f)==expectation(rs,f)+5*f(u));
        assert(c[i].1<=cells::count(ca::rows_in_cells(l,rd),k) && c[i].2<=cells::count(ca::rows_in_cells(r,rd),k));
    }
    assert(ca::bounds(ls,rd,c,true));assert(ca::bounds(rs,rd,c,false));
    ca::visible_ballot(ls,get,voter,gate(),completed(),halt(),admit);
    ca::visible_ballot(rs,get,voter,gate(),completed(),halt(),admit);
    ca::witness_populations(ls,lu,rs,ru,rd,rd,voter,voter,ca::cell_vote(completed(),halt()),c,10);
    assert(c.drop_last() =~= seq![(first,2nat,3nat)]);
    assert(c.drop_last().last()==(first,2nat,3nat) && c.drop_last().drop_last().len()==0 && c.last()==c[1]);
    reveal_with_fuel(ca::credit,3);
    let did=|s:Record|did_stop(s);
    let count_stop=|s:Record|if did(s){1nat}else{0nat};
    assert(count_stop =~= stop);
    assert(stop(x)==0 && stop(y)==1 && stop(z)==0 && stop(u)==1);
    assert(expectation(l,stop)==3 && expectation(r,stop)==7);
    assert(ca::accepted(l,did)==expectation(l,count_stop) && ca::accepted(r,did)==expectation(r,count_stop));
    assert(ca::accepted(l,|s:Record|did_stop(s))==3);
    assert(ca::accepted(r,|s:Record|did_stop(s))==7);
    assert(ca::accepted(l,voter)==7 && ca::accepted(r,voter)==5);
    assert(ca::common(c)==if admit{4nat}else{2nat});
    assert(guarantee(ca::accepted(l,voter),ca::accepted(r,voter),10,10,ca::common(c),1));
    assert(tag(admit)(Record::PrefixOnly).is_none() && tag(admit)(Record::StopA).is_some()==admit);

}
}
}
