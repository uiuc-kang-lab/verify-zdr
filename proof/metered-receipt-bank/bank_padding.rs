// Checked inside metered_receipt_bank so the ledger uses the original Lane views.
verus! {
pub open spec fn hash_lengths(rows:Seq<Lane>)->Seq<nat> decreases rows.len() {
    if rows.len()==0 {Seq::empty()}
    else {
        let prior=hash_lengths(rows.drop_last());let x=rows.last().state();
        if x.hashed {prior.push(x.body.len())} else {prior}
    }
}
pub open spec fn lane_blocks(x:State)->nat {if x.hashed {crate::hash_work::blocks(x.body.len())} else {0}}
pub open spec fn block_total(s:Seq<Lane>)->nat decreases s.len(){
    if s.len()==0{0}else{block_total(s.drop_last())+lane_blocks(s.last().state())}
}
pub proof fn lengths_from_bank<D:Hash>(s:Seq<Lane>)
    requires organized::<D>(s),
    ensures ({
        let lens=hash_lengths(s);
        &&& forall|i:int|0<=i<lens.len() ==> 26<=#[trigger] lens[i]<=61466
        &&& lens.len()==sum(s,Cost::Hashes)
        &&& crate::hash_work::total_bytes(lens)==sum(s,Cost::HashInput)
        &&& crate::hash_work::total_blocks(lens)==block_total(s)
    }),decreases s.len() {
    if s.len()>0 {
        let prior=s.drop_last();let x=s.last().state();let lens=hash_lengths(prior);
        assert forall|i:int|0<=i<prior.len() implies #[trigger] prior[i].valid::<D>() by{assert(prior[i]==s[i]);}
        assert forall|i:int,j:int|0<=i<j<prior.len() implies (#[trigger] prior[i].state()).address!=(#[trigger] prior[j].state()).address by{
            assert(prior[i]==s[i]);assert(prior[j]==s[j]);
        };
        lengths_from_bank::<D>(prior);
        assert(s[s.len()-1].valid::<D>());assert(s.last()==s[s.len()-1]);assert(sound(x));
        if x.hashed {
            assert(26<=x.body.len()<=61466);
            assert(lens.push(x.body.len()).drop_last()=~=lens);
            assert forall|i:int|0<=i<hash_lengths(s).len() implies 26<=#[trigger] hash_lengths(s)[i]<=61466 by{
                if i<lens.len(){assert(hash_lengths(s)[i]==lens[i]);}
            }
        }
    }
}
pub proof fn padding_budget<D:Hash>(bank:&Bank<D>,c:nat,b:nat)
    requires bank.valid(),bank.rows().len()<=c,bank.work(Cost::BodyBytes)<=b,
    ensures ({
       let p=bank.work(Cost::Hashes);let bytes=bank.work(Cost::HashInput);let z=block_total(bank.rows());
       &&& (bytes+9*p+63)/64<=z<= (bytes+72*p)/64
       &&& z<=961*p && z<=961*c
       &&& z<=(b+72*c)/64
    }){
    let s=bank.rows();lengths_from_bank::<D>(s);crate::hash_work::aggregate(hash_lengths(s));bank.stopped_prefix(c,b);
    let bytes=bank.work(Cost::HashInput);let p=bank.work(Cost::Hashes);
    assert((bytes+72*p)/64<=(b+72*c)/64) by(nonlinear_arith) requires bytes<=b,p<=c;
}
proof fn replace_blocks(s:Seq<Lane>,i:int,v:Lane)
    requires 0<=i<s.len(),
    ensures block_total(s.update(i,v))+lane_blocks(s[i].state())==block_total(s)+lane_blocks(v.state()),
    decreases s.len(){
    let after=s.update(i,v);let tail=s.drop_last();
    if i+1==s.len(){assert(after.drop_last()=~=tail);assert(after.last()==v);assert(s.last()==s[i]);}
    else{assert(after.drop_last()=~=tail.update(i,v));assert(after.last()==s.last());assert(s[i]==tail[i]);replace_blocks(tail,i,v);}
}
// Normal registration appends one unhashed row, so its block_total delta is zero.
// The actual addressed dispatch exposes this replacement for every matched call.
pub proof fn charge_blocks<D:Hash>(s:Seq<Lane>,i:int,new:Lane,cmd:Input,r:Reply)
    requires 0<=i<s.len(),s[i].valid::<D>(),new.valid::<D>(),step::<D>(s[i].state(),new.state(),cmd,r),
    ensures ({
        let x=s[i].state();let first=toll(x,cmd,r,Cost::Hashes)==1;
        block_total(s.update(i,new))==block_total(s)+(if first {crate::hash_work::blocks(x.body.len())} else {0nat})
    }){
    let x=s[i].state();let y=new.state();
    cost_step::<D>(x,y,cmd,r,Cost::Hashes);cost_step::<D>(x,y,cmd,r,Cost::HashInput);replace_blocks(s,i,new);
    if x.hashed {assert(y.hashed);assert(x.body.len()==y.body.len());}
}
}
