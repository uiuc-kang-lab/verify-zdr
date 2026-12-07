include!("header_round_loss.rs");

pub mod public_groups {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use header_round::{Local,PublicKey,Offer,Policy,Cases,Visible,eligible};
use ordinary::header_deadline as header;
use header::Attempt;
use round_loss::{Arm,Budget};
use trial_sampling::{tickets,ticket_sum};

verus! {

pub type Hidden<Z>=(Z,Tape);
pub type Picker<Z>=spec_fn(Z,nat,Tape)->Cases;

#[verifier::reject_recursive_types(Z)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
pub struct Layer<Z,S,R,C,T,M,U,A>{
    pub arm:Arm<Z,S,R,C,T,Visible<M>,U,A>,
    pub round:nat,
    pub pick:Picker<Z>,
    pub policy:Policy<M,A>,
}

// Each extension ticket inherits the multiplicity of the hidden prefix that
// produced it. The local eligible law already retains its fair block weight.
pub open spec fn attach(base:Law<Attempt>,part:Law<Attempt>,m:nat)->Law<Attempt>
    decreases part.len(),
{
    if part.len()==0 {base} else {
        let (writer,w)=part.last();
        attach(base,part.drop_last(),m).push((writer,m*w))
    }
}
proof fn attach_mass(base:Law<Attempt>,part:Law<Attempt>,m:nat,b:Bytes)
    ensures header::miss(attach(base,part,m),Some(b))==header::miss(base,Some(b))+m*header::miss(part,Some(b)),
    decreases part.len(),
{
    if part.len()==0 {
        assert(header::miss(part,Some(b))==0);
        assert(m*header::miss(part,Some(b))==0) by(nonlinear_arith) requires header::miss(part,Some(b))==0;
    } else {
        let (a,w)=part.last();let q=if header::matches(a,Some(b)){0nat}else{1nat};
        let prev=attach(base,part.drop_last(),m);let after=attach(base,part,m);
        assert(after.drop_last() =~= prev); assert(after.last()==(a,m*w));
        assert(header::miss(after,Some(b))==header::miss(prev,Some(b))+(m*w)*q);
        assert(header::miss(part,Some(b))==header::miss(part.drop_last(),Some(b))+w*q);
        attach_mass(base,part.drop_last(),m,b);
        assert(m*(header::miss(part.drop_last(),Some(b))+w*q)==m*header::miss(part.drop_last(),Some(b))+(m*w)*q) by(nonlinear_arith);
    }
}
// A public histogram specifies only the unnormalized weight at each byte string.
pub open spec fn public_chunks(obs:Seq<header::Observation>)->Law<Bytes>
    decreases obs.len(),
{
    if obs.len()==0 {Seq::empty()}else{let r=obs.last();public_chunks(obs.drop_last()).push((r.chunk@,r.tickets as nat))}
}
pub open spec fn actual_chunks(rows:Law<Attempt>)->Law<Bytes>{
    pushforward(rows,|a:Attempt|header_round::source_chunk(a))
}
pub open spec fn weight_if(xs:Law<Bytes>,pass:spec_fn(Bytes)->bool)->nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {let (c,w)=xs.last();weight_if(xs.drop_last(),pass)+if pass(c){w}else{0nat}}
}
pub open spec fn frequency(xs:Law<Bytes>,c:Bytes)->nat{weight_if(xs,|x:Bytes|x==c)}
pub open spec fn histogram(obs:Seq<header::Observation>,rows:Law<Attempt>)->bool {
    forall|c:Bytes| #[trigger]frequency(public_chunks(obs),c)==#[trigger]frequency(actual_chunks(rows),c)
}
pub proof fn aligned_histogram(obs:Seq<header::Observation>,rows:Law<Attempt>,dom:header::Domain)
    requires header::aligned(obs,rows,dom),
    ensures histogram(obs,rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let i=rows.len() as int-1;
        assert(header::describes(obs[i],rows[i],dom));
        assert forall|j:int|0<=j<obs.drop_last().len() implies header::describes(#[trigger]obs.drop_last()[j],rows.drop_last()[j],dom) by {assert(header::describes(obs[j],rows[j],dom));}
        aligned_histogram(obs.drop_last(),rows.drop_last(),dom);
        assert(public_chunks(obs).drop_last() =~= public_chunks(obs.drop_last()));
        assert(actual_chunks(rows).drop_last() =~= actual_chunks(rows.drop_last()));
        assert forall|c:Bytes| #[trigger]frequency(public_chunks(obs),c)==#[trigger]frequency(actual_chunks(rows),c) by {
            assert(frequency(public_chunks(obs.drop_last()),c)==frequency(actual_chunks(rows.drop_last()),c));
        }
    } else {assert(obs.len()==0);}
}

// Delete every row with a given label. Removing an atom makes progress even
// when it occurs many times or when all of its tickets have weight zero.
spec fn without(xs:Law<Bytes>,c:Bytes)->Law<Bytes> decreases xs.len(){
    if xs.len()==0{Seq::empty()}else{
        let prior=without(xs.drop_last(),c);
        if xs.last().0==c {prior}else{prior.push(xs.last())}
    }
}
proof fn remove_atom(xs:Law<Bytes>,c:Bytes,pass:spec_fn(Bytes)->bool)
    ensures without(xs,c).len()<=xs.len(),
        xs.len()>0 && xs.last().0==c ==> without(xs,c).len()<xs.len(),
        weight_if(without(xs,c),pass)+(if pass(c){frequency(xs,c)}else{0nat})==weight_if(xs,pass),
        forall|b:Bytes| #[trigger]frequency(without(xs,c),b)==if b==c{0nat}else{frequency(xs,b)},
    decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();let r=xs.last();remove_atom(p,c,pass);
        if r.0!=c {assert(without(xs,c).drop_last() =~= without(p,c));}
        assert forall|b:Bytes| #[trigger]frequency(without(xs,c),b)==(if b==c{0nat}else{frequency(xs,b)}) by {
            assert(frequency(without(p,c),b)==if b==c{0nat}else{frequency(p,b)});
            if r.0==c {} else {}
        }
    }
}
proof fn histogram_test(xs:Law<Bytes>,ys:Law<Bytes>,pass:spec_fn(Bytes)->bool)
    requires forall|c:Bytes| #[trigger]frequency(xs,c)==#[trigger]frequency(ys,c),
    ensures weight_if(xs,pass)==weight_if(ys,pass),
    decreases xs.len()+ys.len(),
{
    if xs.len()>0 || ys.len()>0 {
        let c=if xs.len()>0 {xs.last().0}else{ys.last().0};
        remove_atom(xs,c,pass);remove_atom(ys,c,pass);
        assert forall|b:Bytes| #[trigger]frequency(without(xs,c),b)==#[trigger]frequency(without(ys,c),b) by {
            if b!=c {assert(frequency(xs,b)==frequency(ys,b));}
        }
        histogram_test(without(xs,c),without(ys,c),pass);
        assert(frequency(xs,c)==frequency(ys,c));
    }
}
proof fn public_tallies(obs:Seq<header::Observation>,b:Bytes)
    ensures weight_if(public_chunks(obs),|_:Bytes|true)==header::total(obs),
        weight_if(public_chunks(obs),|c:Bytes|header::starts(b,c))==header::score(obs,b),
    decreases obs.len(),
{
    if obs.len()>0 {
        public_tallies(obs.drop_last(),b);
        assert(public_chunks(obs).drop_last() =~= public_chunks(obs.drop_last()));
    }
}
pub open spec fn valid_lengths(rows:Law<Attempt>)->bool{
    forall|i:int|0<=i<rows.len() ==> header_round::source_chunk(#[trigger] rows[i].0).len()==rows[i].0.accepted
}
proof fn writer_tallies(rows:Law<Attempt>,b:Bytes)
    requires valid_lengths(rows),
    ensures weight_if(actual_chunks(rows),|_:Bytes|true)==weight(rows),
        weight_if(actual_chunks(rows),|c:Bytes|header::starts(b,c))==header::hit(rows,Some(b)),
        header::miss(rows,Some(b))+header::hit(rows,Some(b))==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prior=rows.drop_last();let a=rows.last().0;let c=header_round::source_chunk(a);
        assert forall|i:int|0<=i<prior.len() implies header_round::source_chunk(#[trigger]prior[i].0).len()==prior[i].0.accepted by {assert(prior[i]==rows[i]);}
        writer_tallies(prior,b);
        assert(actual_chunks(rows).drop_last() =~= actual_chunks(prior));
        assert(c.len()==a.accepted);
        assert(header::starts(b,c)==header::matches(a,Some(b)));
        let w=rows.last().1;
        let test=|c:Bytes|header::starts(b,c);
        assert(actual_chunks(rows).last()==(c,w));
        let hit=if header::matches(a,Some(b)){1nat}else{0nat};
        let miss=if header::matches(a,Some(b)){0nat}else{1nat};
        assert(header::hit(rows,Some(b))==header::hit(prior,Some(b))+w*hit);
        assert(header::miss(rows,Some(b))==header::miss(prior,Some(b))+w*miss);
        assert(w*hit+w*miss==w) by(nonlinear_arith) requires (hit==1&&miss==0)||(hit==0&&miss==1);
        if header::matches(a,Some(b)) {
            assert(w*hit==w) by(nonlinear_arith) requires hit==1;
            assert(weight_if(actual_chunks(rows),test)==weight_if(actual_chunks(prior),test)+w);
        } else {
            assert(w*hit==0) by(nonlinear_arith) requires hit==0;
            assert(weight_if(actual_chunks(rows),test)==weight_if(actual_chunks(prior),test));
        }
    } else {assert(actual_chunks(rows).len()==0);}
}
pub proof fn histogram_scores(obs:Seq<header::Observation>,rows:Law<Attempt>,b:Bytes)
    requires histogram(obs,rows),valid_lengths(rows),
    ensures header::score(obs,b)==header::hit(rows,Some(b)),header::total(obs)==weight(rows),
        header::score(obs,b)+header::miss(rows,Some(b))==header::total(obs),
{
    let xs=public_chunks(obs);let ys=actual_chunks(rows);
    public_tallies(obs,b);writer_tallies(rows,b);
    histogram_test(xs,ys,|_:Bytes|true);
    histogram_test(xs,ys,|c:Bytes|header::starts(b,c));
}
proof fn waiting(rows:Law<Attempt>)
    ensures header::hit(rows,None)==0,header::miss(rows,None)==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        waiting(rows.drop_last());let w=rows.last().1;
        assert(header::miss(rows,None)==header::miss(rows.drop_last(),None)+w*1nat);
        assert(w*1nat==w && w*0nat==0) by(nonlinear_arith);
    }
}
pub open spec fn action_score(obs:Seq<header::Observation>,action:Option<Bytes>)->nat{
    match action{Some(b)=>header::score(obs,b),None=>0}
}
proof fn valid_push(rows:Law<Attempt>,a:Attempt,w:nat)
    requires valid_lengths(rows),header_round::source_chunk(a).len()==a.accepted,
    ensures valid_lengths(rows.push((a,w))),
{
    let after=rows.push((a,w));
    assert forall|i:int|0<=i<after.len() implies header_round::source_chunk(#[trigger]after[i].0).len()==after[i].0.accepted by {
        if i<rows.len(){assert(after[i]==rows[i]);}else{assert(after[i].0==a);}
    }
}
proof fn attached_lengths(base:Law<Attempt>,part:Law<Attempt>,m:nat)
    requires valid_lengths(base),valid_lengths(part),
    ensures valid_lengths(attach(base,part,m)),
    decreases part.len(),
{
    if part.len()>0 {
        let prior=part.drop_last();
        assert forall|i:int|0<=i<prior.len() implies header_round::source_chunk(#[trigger]prior[i].0).len()==prior[i].0.accepted by {assert(prior[i]==part[i]);}
        attached_lengths(base,prior,m);
        let (a,w)=part.last();valid_push(attach(base,prior,m),a,m*w);
    }
}
proof fn eligible_lengths(raw:Law<Tape>,pick:Cases,dom:header::Domain)
    requires forall|i:int|0<=i<raw.len() && (#[trigger]pick(raw[i].0)).is_some() ==> dom.contains(pick(raw[i].0).unwrap().source),
    ensures valid_lengths(eligible(raw,pick)),
    decreases raw.len(),
{
    if raw.len()>0 {
        let prior=raw.drop_last();
        assert forall|i:int|0<=i<prior.len() && (#[trigger]pick(prior[i].0)).is_some() implies dom.contains(pick(prior[i].0).unwrap().source) by {assert(prior[i]==raw[i]);}
        eligible_lengths(prior,pick,dom);
        let (b,w)=raw.last();if let Some(row)=pick(b) {
            let a=row.source;assert(dom.contains(a));a.writer.bounds();
            assert(header_round::source_chunk(a).len()==a.accepted);
            valid_push(eligible(prior,pick),a,w);
        }
    }
}

proof fn partition<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat,h:spec_fn(X)->nat)
    requires forall|i:int|0<=i<rows.len() && rows[i].1>0 ==> #[trigger]f(rows[i].0)==g(rows[i].0)+h(rows[i].0),
    ensures expectation(rows,f)==expectation(rows,g)+expectation(rows,h),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let (x,w)=rows.last();
        assert forall|i:int|0<=i<p.len() && p[i].1>0 implies #[trigger] f(p[i].0)==g(p[i].0)+h(p[i].0) by {assert(p[i]==rows[i]);}
        partition(p,f,g,h);
        assert(rows[rows.len()-1]==(x,w));
        if w>0 {assert(f(x)==g(x)+h(x));}
        assert(w*f(x)==w*g(x)+w*h(x)) by(nonlinear_arith) requires w==0||f(x)==g(x)+h(x);
    }
}
proof fn split<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    ensures expectation(rows,|x:X|f(x)+g(x))==expectation(rows,f)+expectation(rows,g),
{partition(rows,|x:X|f(x)+g(x),f,g);}
proof fn mul<X>(rows:Law<X>,f:spec_fn(X)->nat,m:nat)
    ensures expectation(rows,|x:X|m*f(x))==m*expectation(rows,f),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (x,w)=rows.last();let pre=expectation(rows.drop_last(),f);
        mul(rows.drop_last(),f,m);
        assert(m*(pre+w*f(x))==m*pre+w*(m*f(x))) by(nonlinear_arith);
    } else {assert(m*0nat==0) by(nonlinear_arith);}
}

impl<Z,S,R,C,T,M,U,A> Layer<Z,S,R,C,T,M,U,A>{
    pub open spec fn local(self,x:Hidden<Z>)->Local<Z,S,R,C,T,M,U,A>{
        Local{arm:self.arm,setup:x.0,round:self.round,prefix:x.1}
    }
    pub open spec fn active(self,x:Hidden<Z>)->bool{self.arm.live(x.0,self.round,x.1)}
    pub open spec fn in_group(self,x:Hidden<Z>,g:PublicKey<M,A>)->bool{
        self.active(x) && self.local(x).key()==g
    }
    pub open spec fn selection(self,x:Hidden<Z>)->Cases{(self.pick)(x.0,self.round,x.1)}
    pub open spec fn writers(self,x:Hidden<Z>)->Law<Attempt>{eligible(fair(self.arm.width),self.selection(x))}
    pub open spec fn pool(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)->Law<Attempt>
        decreases rows.len(),
    {
        if rows.len()==0 {Seq::empty()} else {
            let (x,w)=rows.last();let prior=self.pool(rows.drop_last(),g);
            if w>0 && self.in_group(x,g) {attach(prior,self.writers(x),w)}else{prior}
        }
    }
    pub open spec fn observed(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)->bool{
        forall|i:int|0<=i<rows.len() && rows[i].1>0 && self.in_group(#[trigger] rows[i].0,g) ==>
            self.local(rows[i].0).ready(self.selection(rows[i].0),self.policy)
    }
    pub open spec fn valid(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)->bool{
        let o=(self.policy)(g);
        header_round::prepared(o) && histogram(o.profile,self.pool(rows,g)) && self.observed(rows,g)
    }
    proof fn pool_lengths(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)
        requires self.observed(rows,g),
        ensures valid_lengths(self.pool(rows,g)),
        decreases rows.len(),
    {
        if rows.len()>0 {
            let prior=rows.drop_last();let (x,w)=rows.last();
            assert forall|i:int|0<=i<prior.len() && prior[i].1>0 && self.in_group(#[trigger] prior[i].0,g)
                implies self.local(prior[i].0).ready(self.selection(prior[i].0),self.policy) by {assert(prior[i]==rows[i]);}
            self.pool_lengths(prior,g);
            if w>0 && self.in_group(x,g) {
                let local=self.local(x);let pick=self.selection(x);let o=(self.policy)(g);
                assert(local.ready(pick,self.policy));
                let raw=fair(self.arm.width);fair_support(self.arm.width);
                assert forall|i:int|0<=i<raw.len() && (#[trigger]pick(raw[i].0)).is_some() implies o.domain.contains(pick(raw[i].0).unwrap().source) by {
                    let b=raw[i].0;assert(header_round::fits_case(local.outputs(b).0,local.outputs(b).1,pick(b),o));
                }
                eligible_lengths(raw,pick,o.domain);
                attached_lengths(self.pool(prior,g),self.writers(x),w);
            }
        }
    }
    pub proof fn profile_tests(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,action:Option<Bytes>)
        requires self.valid(rows,g),
        ensures ({
            let o=(self.policy)(g);let writers=self.pool(rows,g);
            &&& header::total(o.profile)==weight(writers)
            &&& action_score(o.profile,action)==header::hit(writers,action)
            &&& action_score(o.profile,action)+header::miss(writers,action)==header::total(o.profile)
        }),
    {
        let o=(self.policy)(g);let writers=self.pool(rows,g);self.pool_lengths(rows,g);
        match action{
            Some(b)=>histogram_scores(o.profile,writers,b),
            None=>{histogram_scores(o.profile,writers,Seq::empty());waiting(writers);}
        }
    }
    pub open spec fn contribution(self,x:Hidden<Z>,d:Difference)->nat{
        if self.active(x){self.arm.first_hits(x.0,self.round,x.1,d)}else{0}
    }
    pub open spec fn other_public(self,x:Hidden<Z>,g:PublicKey<M,A>)->nat{
        if self.in_group(x,g){self.local(x).other_public(self.selection(x),(self.policy)(g))}else{0}
    }
    pub open spec fn private_event(self,x:Hidden<Z>,g:PublicKey<M,A>)->nat{
        if self.in_group(x,g){self.local(x).private_event()}else{0}
    }
    proof fn pool_mass(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)
        ensures ({
            let b=(self.policy)(g).bytes;
            expectation(rows,|x:Hidden<Z>|if self.in_group(x,g){header::miss(self.writers(x),Some(b))}else{0nat})
                ==header::miss(self.pool(rows,g),Some(b))
        }),
        decreases rows.len(),
    {
        let b=(self.policy)(g).bytes;
        let amount=|x:Hidden<Z>|if self.in_group(x,g){header::miss(self.writers(x),Some(b))}else{0nat};
        if rows.len()>0 {
            let (x,w)=rows.last();let prior=rows.drop_last();self.pool_mass(prior,g);
            if w>0 && self.in_group(x,g) {attach_mass(self.pool(prior,g),self.writers(x),w,b);}
            else {assert(w*amount(x)==0) by(nonlinear_arith) requires w==0||amount(x)==0;}
            assert(expectation(rows,amount)==expectation(prior,amount)+w*amount(x));
        } else {assert(self.pool(rows,g).len()==0);}
    }
    pub open spec fn group_hits(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,d:Difference)->nat {
        expectation(rows,|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,d)}else{0nat})
    }
    pub open spec fn charge(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>,d:Difference)->nat{
        let o=(self.policy)(g);
        match d {
            Difference::Public=>(header::total(o.profile)-header::score(o.profile,o.bytes)) as nat+
                expectation(rows,|x:Hidden<Z>|self.other_public(x,g)),
            Difference::Private=>expectation(rows,|x:Hidden<Z>|self.private_event(x,g)),
        }
    }
    pub proof fn group(self,rows:Law<Hidden<Z>>,g:PublicKey<M,A>)
        requires self.valid(rows,g),
        ensures self.group_hits(rows,g,Difference::Public)==self.charge(rows,g,Difference::Public),
            self.group_hits(rows,g,Difference::Private)==self.charge(rows,g,Difference::Private),
            header::score((self.policy)(g).profile,(self.policy)(g).bytes)<=header::total((self.policy)(g).profile),
            header::total((self.policy)(g).profile)==weight(self.pool(rows,g)),
            ({let o=(self.policy)(g); forall|s:Bytes| o.domain.permits(Some(s)) ==>
                #[trigger]header::score(o.profile,s)<=header::score(o.profile,o.bytes)}),
    {
        let o=(self.policy)(g);
        let pubhit=|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,Difference::Public)}else{0nat};
        let privhit=|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,Difference::Private)}else{0nat};
        let missing=|x:Hidden<Z>|if self.in_group(x,g){header::miss(self.writers(x),Some(o.bytes))}else{0nat};
        let residue=|x:Hidden<Z>|self.other_public(x,g);let privcost=|x:Hidden<Z>|self.private_event(x,g);
        assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger]pubhit(rows[i].0)==missing(rows[i].0)+residue(rows[i].0)
            && privhit(rows[i].0)==privcost(rows[i].0) by {
            let x=rows[i].0;if self.in_group(x,g) {self.local(x).decompose(self.selection(x),self.policy);}
        }
        partition(rows,pubhit,missing,residue);
        assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger] privhit(rows[i].0)==privcost(rows[i].0)+0nat by {
            let x=rows[i].0;if self.in_group(x,g) {self.local(x).decompose(self.selection(x),self.policy);}
        }
        partition(rows,privhit,privcost,|_:Hidden<Z>|0nat);
        finite_oracle::constant(rows,|_:Hidden<Z>|0nat,0);
        assert(weight(rows)*0nat==0) by(nonlinear_arith);
        self.pool_mass(rows,g);self.profile_tests(rows,g,Some(o.bytes));
        assert(header::from_profile(o.bins,o.domain,o.profile));
        assert(header::selected(o.bins,Some(o.bytes)));
        assert forall|s:Bytes|o.domain.permits(Some(s)) implies #[trigger]header::score(o.profile,s)<=header::score(o.profile,o.bytes) by {
            assert(header::listed(o.bins,s));
            let i=choose|i:int|0<=i<o.bins.len() && #[trigger]o.bins[i].bytes@==s;
            let j=choose|j:int|0<=j<o.bins.len() && #[trigger]o.bins[j].bytes@==o.bytes &&
                forall|k:int|0<=k<o.bins.len() ==> #[trigger]o.bins[k].weight<=o.bins[j].weight;
            assert(o.bins[i].weight<=o.bins[j].weight);
        }
    }
    pub open spec fn fallback(self,rows:Law<Hidden<Z>>,gs:Seq<PublicKey<M,A>>,d:Difference)->nat{
        expectation(rows,|x:Hidden<Z>|if gs.contains(self.local(x).key()){0nat}else{self.contribution(x,d)})
    }
    pub open spec fn charges(self,rows:Law<Hidden<Z>>,gs:Seq<PublicKey<M,A>>,d:Difference)->nat
        decreases gs.len(),
    {
        if gs.len()==0{0}else{self.charges(rows,gs.drop_last(),d)+self.charge(rows,gs.last(),d)}
    }
    pub open spec fn table_ok(self,rows:Law<Hidden<Z>>,gs:Seq<PublicKey<M,A>>)->bool{
        gs.no_duplicates() && forall|i:int|0<=i<gs.len() ==> self.valid(rows,#[trigger] gs[i])
    }
    pub proof fn all_groups(self,rows:Law<Hidden<Z>>,gs:Seq<PublicKey<M,A>>,d:Difference)
        requires self.table_ok(rows,gs),
        ensures expectation(rows,|x:Hidden<Z>|self.contribution(x,d))==self.charges(rows,gs,d)+self.fallback(rows,gs,d),
        decreases gs.len(),
    {
        if gs.len()>0 {
            let earlier=gs.drop_last();let g=gs.last();assert(gs==earlier.push(g));
            assert(!earlier.contains(g)) by {
                if earlier.contains(g) {let i=earlier.index_of(g);assert(gs[i]==gs[gs.len()-1]);}
            }
            assert(earlier.no_duplicates());
            assert forall|i:int|0<=i<earlier.len() implies self.valid(rows,#[trigger] earlier[i]) by {assert(earlier[i]==gs[i]);}
            self.all_groups(rows,earlier,d);self.group(rows,g);
            let before=|x:Hidden<Z>|if earlier.contains(self.local(x).key()){0nat}else{self.contribution(x,d)};
            let after=|x:Hidden<Z>|if gs.contains(self.local(x).key()){0nat}else{self.contribution(x,d)};
            let hit=|x:Hidden<Z>|if self.in_group(x,g){self.contribution(x,d)}else{0nat};
            assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger] before(rows[i].0)==after(rows[i].0)+hit(rows[i].0) by {
                let x=rows[i].0;let key=self.local(x).key();
                assert(gs.contains(key)==(earlier.contains(key)||g==key));
            }
            partition(rows,before,after,hit);
            match d{Difference::Public=>{},Difference::Private=>{}}
        } else {
            let remaining=|x:Hidden<Z>|if gs.contains(self.local(x).key()){0nat}else{self.contribution(x,d)};
            assert forall|x:Hidden<Z>| #[trigger] remaining(x)==self.contribution(x,d) by {assert(!gs.contains(self.local(x).key()));}
            finite_oracle::agree(rows,remaining,|x:Hidden<Z>|self.contribution(x,d));
        }
    }
    pub proof fn complete_keys(self,rows:Law<Hidden<Z>>,gs:Seq<PublicKey<M,A>>,d:Difference)
        requires forall|i:int|0<=i<rows.len() && rows[i].1>0 && self.active(#[trigger]rows[i].0) ==>
            gs.contains(self.local(rows[i].0).key()),
        ensures self.fallback(rows,gs,d)==0,
    {
        let remaining=|x:Hidden<Z>|if gs.contains(self.local(x).key()){0nat}else{self.contribution(x,d)};
        let zero=|_:Hidden<Z>|0nat;
        assert forall|i:int|0<=i<rows.len() && rows[i].1>0 implies #[trigger]remaining(rows[i].0)==zero(rows[i].0)+zero(rows[i].0) by {
            let x=rows[i].0;if self.active(x) {assert(gs.contains(self.local(x).key()));}
        }
        partition(rows,remaining,zero,zero);finite_oracle::constant(rows,zero,0);
        assert(weight(rows)*0nat==0) by(nonlinear_arith);
    }
    pub open spec fn budget(self)->Budget<Z>{|z:Z,k:nat,p:Tape,d:Difference|self.arm.first_hits(z,k,p,d)}
    pub open spec fn history(self,setup:Law<Z>)->Law<Hidden<Z>>{tickets(setup,self.round*self.arm.width)}
    pub open spec fn increment(self,setup:Law<Z>,gs:Seq<PublicKey<M,A>>,d:Difference)->nat {
        let rows=self.history(setup);self.charges(rows,gs,d)+self.fallback(rows,gs,d)
    }
    pub open spec fn seed(self,z:Z,d:Difference)->nat{
        expectation(fair(self.round*self.arm.width),|p:Tape|self.contribution((z,p),d))
    }
    proof fn over_setup(self,setup:Law<Z>,d:Difference)
        ensures expectation(self.history(setup),|x:Hidden<Z>|self.contribution(x,d))==expectation(setup,|z:Z|self.seed(z,d)),
    {
        let n=self.round*self.arm.width;
        let f=|x:Hidden<Z>|self.contribution(x,d);
        let inner=|z:Z|expectation(fair(n),|p:Tape|f((z,p)));
        ticket_sum(setup,n,f);
        assert forall|z:Z| #[trigger]self.seed(z,d)==inner(z) by {
            assert((|p:Tape|self.contribution((z,p),d)) =~= (|p:Tape|f((z,p))));
        }
        finite_oracle::agree(setup,|z:Z|self.seed(z,d),inner);
    }
    pub proof fn application_cost(self,setup:Law<Z>,gs:Seq<PublicKey<M,A>>)
        requires self.table_ok(self.history(setup),gs),
        ensures ({
            let a=self.arm;let k=self.round;let B=weight(fair(a.width));let budget=self.budget();
            &&& a.supported(budget,setup,k+1)
            &&& weight(tickets(setup,(k+1)*a.width))==weight(setup)*finite_oracle::power(2,(k+1)*a.width)
            &&& a.total(budget,setup,k+1)==B*a.total(budget,setup,k)
                +self.increment(setup,gs,Difference::Public)+self.increment(setup,gs,Difference::Private)
            &&& shared_bit::loss(a.left,a.right,trial_sampling::pairs(a.source,a.game,a.observer,a.mask,
                trial_sampling::Horizon{rounds:k+1,bits_per_round:a.width},setup))<=a.total(budget,setup,k+1)
        }),
    {
        let a=self.arm;let k=self.round;let w=a.width;let B=weight(fair(w));let budget=self.budget();
        let rows=self.history(setup);
        let pubd=Difference::Public;let privd=Difference::Private;
        self.all_groups(rows,gs,pubd);self.all_groups(rows,gs,privd);
        let old=|z:Z|a.cap(budget,z,k,pubd)+a.cap(budget,z,k,privd);
        let next=|z:Z|a.cap(budget,z,k+1,pubd)+a.cap(budget,z,k+1,privd);
        let per=|z:Z,d:Difference|self.seed(z,d);
        let delta=|z:Z|per(z,pubd)+per(z,privd);
        assert forall|z:Z,d:Difference| #[trigger] per(z,d)==expectation(fair(k*w),|p:Tape|a.guarded(budget,z,k,p,d)) by {
            assert((|p:Tape|self.contribution((z,p),d)) =~= (|p:Tape|a.guarded(budget,z,k,p,d)));
        }
        assert forall|z:Z| #[trigger] next(z)==B*old(z)+delta(z) by {
            let x=a.cap(budget,z,k,pubd);let y=a.cap(budget,z,k,privd);
            assert(a.cap(budget,z,k+1,pubd)==B*x+per(z,pubd));
            assert(a.cap(budget,z,k+1,privd)==B*y+per(z,privd));
            assert(B*(x+y)==B*x+B*y) by(nonlinear_arith);
        }
        let scaled=|z:Z|B*old(z);
        partition(setup,next,scaled,delta);mul(setup,old,B);
        let pubseed=|z:Z|per(z,pubd);let privseed=|z:Z|per(z,privd);
        split(setup,pubseed,privseed);
        assert(delta =~= (|z:Z|pubseed(z)+privseed(z)));
        assert(expectation(setup,delta)==expectation(setup,pubseed)+expectation(setup,privseed));
        self.over_setup(setup,pubd);self.over_setup(setup,privd);
        assert((|z:Z|per(z,pubd)) =~= (|z:Z|self.seed(z,pubd)));
        assert((|z:Z|per(z,privd)) =~= (|z:Z|self.seed(z,privd)));
        assert(expectation(rows,|x:Hidden<Z>|self.contribution(x,pubd))==self.increment(setup,gs,pubd));
        assert(expectation(rows,|x:Hidden<Z>|self.contribution(x,privd))==self.increment(setup,gs,privd));
        assert(expectation(setup,|z:Z|per(z,pubd))==self.increment(setup,gs,pubd));
        assert(expectation(setup,|z:Z|per(z,privd))==self.increment(setup,gs,privd));
        assert(expectation(setup,delta)==self.increment(setup,gs,pubd)+self.increment(setup,gs,privd));
        assert(expectation(setup,scaled)==B*expectation(setup,old));
        assert(a.total(budget,setup,k+1)==expectation(setup,next));
        assert(a.total(budget,setup,k)==expectation(setup,old));
        assert(a.supported(budget,setup,k+1));
        trial_sampling::ticket_weight(setup,(k+1)*w);fair_support((k+1)*w);
        a.local_loss(budget,setup,k+1);
    }
}

// A checkable experiment with both a hidden setup and a hidden first block.
// The setup numbered two stops after its first publication. Setup three emits
// a different next signal and therefore belongs to a different public group.
pub type DemoState=(u8,Option<Tape>);
pub type Schedules=spec_fn(u8,Tape)->header_round::Table;
pub type Demo=Layer<u8,DemoState,DemoState,Tape,Tape,Bytes,(),()>;
pub open spec fn first_row(o:Offer)->Round<Visible<Bytes>> {
    Round{signal:Seq::empty(),public:Visible{transfer:header_round::TransferView::Response(o.owner,o.domain.prefix),
        feedback:Seq::empty()},private:Seq::empty()}
}
pub open spec fn public_key(o:Offer,z:u8)->PublicKey<Bytes,()> {
    PublicKey{past:host_history(seq![first_row(o)]),signal:if z==3 {seq![7u8]}else{Seq::empty()},command:()}
}
pub open spec fn demo_world(o:Offer,tables:Schedules,left:bool)->World<DemoState,Tape,Visible<Bytes>,(),()> {
    |s:DemoState,u:(),action:(),b:Tape| match s.1 {
        None=>((s.0,Some(b)),first_row(o).public,Seq::empty()),
        Some(p)=>{let (_,visible,private)=header_round::fixture_world(o,tables(s.0,p),left)(true,u,action,b);
            (s,visible,private)}
    }
}
pub open spec fn demo(o:Offer,tables:Schedules,w:nat)->Demo {
    let sample=trial_sampling::Sampling{initial:|z:u8|(z,None::<Tape>),draw:|_:u8,i:int,raw:Tape|raw.skip(i*w as int)};
    let observer=|z:u8|trial_sampling::Strategies{env:|h:History<Visible<Bytes>>|
        if h.len()==0 {Some(((),Seq::empty()))} else if h.len()==1 && z!=2 {Some(((),public_key(o,z).signal))}else{None},
        host:|_:HostHistory<Visible<Bytes>>,_:Bytes|(),test:|_:History<Visible<Bytes>>|false};
    Layer{round:1,arm:Arm{left:demo_world(o,tables,true),right:demo_world(o,tables,false),width:w,source:sample,game:sample,
        observer,mask:|_:u8| (|_:Tape|false)},policy:|_:PublicKey<Bytes,()>|o,
        pick:|z:u8,_:nat,p:Tape| (|b:Tape|tables(z,p)(b).writes)}
}
proof fn identity(t:Tape)
    ensures causal_coin_tree::transform(|_:Tape|false,t)==t,
    decreases t.len(),
{
    if t.len()>0 {identity(t.drop_last());assert(t.drop_last().push(t.last()) =~= t);}
    else {assert(t =~= Seq::<bool>::empty());}
}
pub proof fn reached(o:Offer,tables:Schedules,w:nat,z:u8,p:Tape)
    requires p.len()==w,header_round::prepared(o),
        forall|b:Tape|b.len()==w && (#[trigger]tables(z,p)(b)).writes.is_some() ==>
            header_round::admits(tables(z,p)(b).writes.unwrap(),o),
    ensures ({
        let l=demo(o,tables,w);let x=(z,p);let local=l.local(x);
        &&& l.active(x)==(z!=2)
        &&& z!=2 ==> local.key()==public_key(o,z) && local.ready(l.selection(x),l.policy)
        &&& l.in_group(x,public_key(o,0))==(z!=2 && z!=3)
    }),
{
    let l=demo(o,tables,w);let a=l.arm;let x=(z,p);let h=l.local(x);
    let empty=Seq::<bool>::empty();assert(empty+p =~= p);
    a.new_block(z,0,empty,p);identity(p);
    assert(p.take(w as int).skip(0) =~= p);
    assert(a.pair(z,1,p).tape[0]==(p,p));
    assert(a.cursor(z,0,empty)==round_loss::Cursor::<DemoState,DemoState,Visible<Bytes>>::Matched((z,None),(z,None),Seq::empty()));
    assert(a.cursor(z,1,p)==round_loss::Cursor::<DemoState,DemoState,Visible<Bytes>>::Matched((z,Some(p)),(z,Some(p)),seq![first_row(o)]));
    assert(l.active(x)==(z!=2));
    if z!=2 {
        assert(h.live());
        assert(h.key()==public_key(o,z));
        assert forall|b:Tape| b.len()==w implies #[trigger]header_round::fits_case(h.outputs(b).0,h.outputs(b).1,l.selection(x)(b),o) by {
            let ab=p+b;identity(ab);
            assert(ab.take(2*w as int).skip(w as int) =~= b);
            assert(a.pair(z,2,ab).tape[1]==(b,b));
            if let Some(row)=tables(z,p)(b).writes {assert(header_round::admits(row,o));}
        }
        assert(h.ready(l.selection(x),l.policy));
        if z==3 {assert(public_key(o,z).signal.len()!=public_key(o,0).signal.len());}
        else {assert(public_key(o,z)==public_key(o,0));}
    }
}

proof fn pushed_indices<X,Y>(rows:Law<X>,f:spec_fn(X)->Y)
    ensures pushforward(rows,f).len()==rows.len(),
        forall|i:int|0<=i<rows.len() ==> #[trigger]pushforward(rows,f)[i]==(f(rows[i].0),rows[i].1),
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre=rows.drop_last();pushed_indices(pre,f);
        assert forall|i:int|0<=i<rows.len() implies #[trigger]pushforward(rows,f)[i]==(f(rows[i].0),rows[i].1) by {
            if i<pre.len() {assert(rows[i]==pre[i]);assert(pushforward(rows,f)[i]==pushforward(pre,f)[i]);}
        }
    }
}
pub proof fn ticket_lengths<Z>(setup:Law<Z>,n:nat)
    ensures forall|i:int|0<=i<tickets(setup,n).len() ==> (#[trigger]tickets(setup,n)[i]).0.1.len()==n,
    decreases setup.len(),
{
    if setup.len()>0 {
        let prior=tickets(setup.drop_last(),n);let (z,w)=setup.last();
        let tag=|p:Tape|(z,p);let tagged=pushforward(fair(n),tag);let copies=trial_sampling::copies(tagged,w);
        ticket_lengths(setup.drop_last(),n);fair_support(n);pushed_indices(fair(n),tag);
        assert(tickets(setup,n)==prior+copies);
        assert forall|i:int|0<=i<tickets(setup,n).len() implies (#[trigger]tickets(setup,n)[i]).0.1.len()==n by {
            if i<prior.len() {assert(tickets(setup,n)[i]==prior[i]);} else {
                let j=i-prior.len() as int;assert(tickets(setup,n)[i]==copies[j]);
                assert(tagged[j].0==(z,fair(n)[j].0));
            }
        }
    }
}
pub proof fn demo_application(o:Offer,tables:Schedules,w:nat,setup:Law<u8>)
    requires header_round::prepared(o),
        forall|z:u8,p:Tape,b:Tape|p.len()==w && b.len()==w && (#[trigger]tables(z,p)(b)).writes.is_some() ==>
            header_round::admits(tables(z,p)(b).writes.unwrap(),o),
        ({let l=demo(o,tables,w);histogram(o.profile,l.pool(l.history(setup),public_key(o,0)))}),
    ensures ({
        let l=demo(o,tables,w);let g=public_key(o,0);let gs=seq![g];let budget=l.budget();let rows=l.history(setup);
        &&& l.valid(rows,g)
        &&& l.group_hits(rows,g,Difference::Public)==l.charge(rows,g,Difference::Public)
        &&& l.group_hits(rows,g,Difference::Private)==l.charge(rows,g,Difference::Private)
        &&& l.arm.total(budget,setup,2)==weight(fair(w))*l.arm.total(budget,setup,1)
            +l.increment(setup,gs,Difference::Public)+l.increment(setup,gs,Difference::Private)
    }),
{
    let l=demo(o,tables,w);let g=public_key(o,0);let rows=l.history(setup);
    ticket_lengths(setup,w);assert(l.round*l.arm.width==w) by(nonlinear_arith) requires l.round==1,l.arm.width==w;
    assert forall|i:int|0<=i<rows.len() && rows[i].1>0 && l.in_group(#[trigger]rows[i].0,g) implies
        l.local(rows[i].0).ready(l.selection(rows[i].0),l.policy) by {
        let (z,p)=rows[i].0;
        reached(o,tables,w,z,p);
    }
    assert(l.valid(rows,g));l.group(rows,g);
    let gs=seq![g];assert(gs.no_duplicates());
    assert forall|i:int|0<=i<gs.len() implies l.valid(rows,#[trigger]gs[i]) by {assert(gs[i]==g);}
    l.application_cost(setup,gs);
}

}
}
