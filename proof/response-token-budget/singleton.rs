//! Distinct public body lengths of empty and single-token selected text decodes.
use confined_inference::tokenizer::{self, verified_decode as d, verified_tables as tables};
use vstd::prelude::*;

verus! {

/// A successful prefix can be replayed with exactly its emitted-byte budget.
/// Pending UTF-8 state is independent of the output buffer size.
proof fn feed_at_capacity(bytes:Seq<u8>, i:nat, cap:nat, other:nat, pending:Seq<u8>, out:Seq<u8>)
    requires i<=bytes.len(), d::feed_prefix(Seq::empty(),bytes,cap,i)==Ok((pending,out)),
        out.len()<=other,
    ensures d::feed_prefix(Seq::empty(),bytes,other,i)==Ok((pending,out)),
    decreases i,
{
    reveal(d::feed_prefix);
    if i>0 {
        let j=(i-1) as nat;
        if let Ok((p,b))=d::feed_prefix(Seq::empty(),bytes,cap,j) {
            let next=d::byte_step(p,bytes[j as int]);
            assert(out==b+next.1);
            feed_at_capacity(bytes,j,cap,other,p,b);
        }
    }
}

pub proof fn singleton_capacity(id:u32,cap:nat,other:nat,body:Seq<u8>)
    requires d::decode_model(seq![id],true,cap)==Ok(body), body.len()<=other,
    ensures d::decode_model(seq![id],true,other)==Ok(body), id<tokenizer::VOCABULARY,
{
    let ids=seq![id];
    reveal_with_fuel(d::text_prefix,2);
    if let Ok((p,out))=d::push_model(Seq::empty(),id,true,cap) {
        assert(d::text_prefix(ids,true,cap,1)==Ok((p,out))) by {
            assert(Seq::<u8>::empty()+out =~= out);
        }
        if let Ok(tail)=d::finish_model(p,(cap-out.len()) as nat) {
            assert(body==out+tail);
            if !tables::special(id) {
                if let Ok(bytes)=tables::token_model(id) {
                    feed_at_capacity(bytes,bytes.len(),cap,other,p,out);
                }
            }
            assert(d::finish_model(p,(other-out.len()) as nat)==Ok(tail));
            assert(d::text_prefix(ids,true,other,1)==Ok((p,out)));
        }
    }
}

/// The selected generation path may end without a token, or select an ID from
/// the padding between the tokenizer and the model vocabulary.
pub proof fn empty_and_padding(cap:nat,id:u32)
    ensures d::decode_model(Seq::empty(),true,cap)==Ok(Seq::empty()),
        id>=tokenizer::VOCABULARY ==> d::decode_model(seq![id],true,cap)==Err(tokenizer::TokenizerError::InvalidToken),
{
    reveal_with_fuel(d::text_prefix,2);
    assert(Seq::<u8>::empty()+Seq::<u8>::empty() =~= Seq::<u8>::empty());
}

/// Each mark refers to the result of the production decoder, including skipped
/// special IDs. An invalid table ID or an insufficient output buffer adds no mark.
pub open spec fn decoded(id:u32)->Option<nat> {
    match d::decode_model(seq![id],true,144) { Ok(b)=>Some(b.len()), Err(_)=>None }
}

pub open spec fn seen(end:u32,n:nat)->bool {
    n==0 || exists|id:u32| id<end && #[trigger] decoded(id)==Some(n)
}

proof fn next_id(id:u32,n:nat)
    requires id<tokenizer::VOCABULARY,
    ensures seen((id+1) as u32,n)==(seen(id,n)||decoded(id)==Some(n)),
{
    if decoded(id)==Some(n) {
        assert(exists|j:u32| j<id+1 && #[trigger] decoded(j)==Some(n));
    }
    if n!=0 && seen((id+1) as u32,n) {
        let j=choose|j:u32| j<id+1 && #[trigger] decoded(j)==Some(n);
        if j!=id {assert(j<id);}
    }
}

pub struct Support { lengths:Vec<u32> }

pub open spec fn prefix_count(xs:Seq<u32>,cap:u32,n:nat)->nat
    recommends n<=xs.len(),
    decreases n,
{
    if n==0 {0} else {
        prefix_count(xs,cap,(n-1) as nat) + if xs[n-1]<=cap {1nat} else {0nat}
    }
}

impl Support {
    pub closed spec fn lengths(&self)->Seq<u32> { self.lengths@ }
    pub open spec fn valid(&self)->bool {
        let xs=self.lengths();
        &&& 0<xs.len()<=145 && xs[0]==0
        &&& forall|i:int| 0<=i<xs.len() ==> #[trigger] xs[i]<=144
        &&& forall|i:int,j:int| 0<=i<j<xs.len() ==> #[trigger] xs[i]<#[trigger] xs[j]
        &&& forall|n:u32| n<=144 ==> xs.contains(n)==#[trigger] seen(tokenizer::VOCABULARY,n as nat)
    }
    pub open spec fn eligible(&self,cap:u32)->nat {
        prefix_count(self.lengths(),cap,self.lengths().len())
    }

    /// Only the public tokenizer and its fixed, skip-special rule are consulted.
    pub fn build()->(support:Self)
        ensures support.valid(),
    {
        let mut flags=[false;145];
        flags[0]=true;
        let mut id=0u32;
        let mut output=[0u8;144];
        while id<tokenizer::VOCABULARY
            invariant id<=tokenizer::VOCABULARY,
                forall|n:int| 0<=n<145 ==> #[trigger] flags@[n]==seen(id,n as nat),
            decreases tokenizer::VOCABULARY-id,
        {
            let ids=[id];
            assert(ids@ =~= seq![id]);
            let ghost prior=flags@;
            let result=tokenizer::decode(&ids,&mut output,true);
            if let Ok(n)=result {
                assert(decoded(id)==Some(n as nat));
                flags[n]=true;
            }
            assert forall|k:int| 0<=k<145 implies #[trigger] flags@[k]==seen((id+1) as u32,k as nat) by {
                next_id(id,k as nat);
                assert(prior[k]==seen(id,k as nat));
            }
            id+=1;
        }
        let mut lengths:Vec<u32>=Vec::new();
        let mut n=0usize;
        while n<145
            invariant n<=145, lengths.len()<=n,
                n>0 ==> lengths.len()>0 && lengths@[0]==0,
                forall|i:int| 0<=i<lengths.len() ==> #[trigger] lengths@[i]<n,
                forall|i:int,j:int| 0<=i<j<lengths.len() ==> #[trigger] lengths@[i]<#[trigger] lengths@[j],
                forall|k:u32| k<n ==> lengths@.contains(k)==#[trigger] seen(tokenizer::VOCABULARY,k as nat),
                forall|k:int| 0<=k<145 ==> #[trigger] flags@[k]==seen(tokenizer::VOCABULARY,k as nat),
            decreases 145-n,
        {
            let ghost before=lengths@;
            if flags[n] { lengths.push(n as u32); }
            assert forall|k:u32| k<n+1 implies lengths@.contains(k)==#[trigger] seen(tokenizer::VOCABULARY,k as nat) by {
                if k==n {
                    assert(!before.contains(k));
                    if flags@[n as int] {assert(lengths@[before.len() as int]==k);}
                } else if flags@[n as int] {
                    if before.contains(k) {
                        let j=choose|j:int| 0<=j<before.len() && #[trigger] before[j]==k;
                        assert(lengths@[j]==k);
                    }
                    if lengths@.contains(k) {
                        let j=choose|j:int| 0<=j<lengths.len() && #[trigger] lengths@[j]==k;
                        assert(j<before.len());
                        assert(before[j]==k);
                    }
                }
            }
            n+=1;
        }
        Support{lengths}
    }

    /// Count the distinct successful lengths at or below a public body cap.
    pub fn count(&self,cap:u32)->(count:usize)
        requires self.valid(),
        ensures count==self.eligible(cap), 1<=count<=self.lengths().len(),
    {
        let mut i=0usize;
        let mut count=0usize;
        while i<self.lengths.len()
            invariant self.valid(), i<=self.lengths.len(), count<=i, i>0 ==> count>0,
                count==prefix_count(self.lengths(),cap,i as nat),
            decreases self.lengths.len()-i,
        {
            if self.lengths[i]<=cap {count+=1;}
            assert(prefix_count(self.lengths(),cap,i as nat+1)==count);
            i+=1;
        }
        count
    }

    pub fn select(&self,rank:usize)->(n:u32)
        requires self.valid(),rank<self.lengths().len(),
        ensures n==self.lengths()[rank as int],
    { self.lengths[rank] }

    proof fn eligible_prefix(&self,cap:u32,n:nat)
        requires self.valid(),n<=self.lengths().len(),
        ensures prefix_count(self.lengths(),cap,n)<=n,
            forall|i:int| 0<=i<n ==> ((i<prefix_count(self.lengths(),cap,n))==(#[trigger] self.lengths()[i]<=cap)),
        decreases n,
    {
        if n>0 {
            let j=(n-1) as nat;
            self.eligible_prefix(cap,j);
            if self.lengths()[j as int]<=cap {
                assert(prefix_count(self.lengths(),cap,j)==j) by {
                    if prefix_count(self.lengths(),cap,j)<j {
                        let i=prefix_count(self.lengths(),cap,j) as int;
                        assert(self.lengths()[i]<self.lengths()[j as int]);
                    }
                }
            }
        }
    }

    pub proof fn eligible_bounds(&self,cap:u32)
        requires self.valid(),
        ensures 1<=self.eligible(cap)<=self.lengths().len(),
    { self.eligible_prefix(cap,self.lengths().len()); assert(self.lengths()[0]==0); }

    pub proof fn rank_fits(&self,cap:u32,rank:int)
        requires self.valid(),0<=rank<self.lengths().len(),
        ensures (rank<self.eligible(cap))==(self.lengths()[rank]<=cap),
    { self.eligible_prefix(cap,self.lengths().len()); }

    pub proof fn contains_at_rank(&self,n:u32,cap:u32)
        requires self.valid(),self.lengths().contains(n),n<=cap,
        ensures self.eligible(cap)<=self.lengths().len(),
            exists|i:int| 0<=i<self.eligible(cap) && #[trigger] self.lengths()[i]==n
                && forall|j:int| 0<=j<self.lengths().len() && #[trigger] self.lengths()[j]==n ==> j==i,
    {
        let i=choose|i:int| 0<=i<self.lengths().len() && #[trigger] self.lengths()[i]==n;
        self.eligible_prefix(cap,self.lengths().len());
        assert forall|j:int| 0<=j<self.lengths().len() && #[trigger] self.lengths()[j]==n implies j==i by {
            if j<i {assert(self.lengths()[j]<self.lengths()[i]);}
            if i<j {assert(self.lengths()[i]<self.lengths()[j]);}
        }
    }

    /// For zero generated tokens, end-of-stream repair emits nothing. For one
    /// token, successful text is independent of the selected output capacity.
    pub proof fn covers(&self,tokens:Seq<u32>,cap:nat,body:Seq<u8>)
        requires self.valid(), crate::budget::table_bound(), tokens.len()<=1,
            d::decode_model(tokens,true,cap)==Ok(body),
        ensures body.len()<=144, self.lengths().contains(body.len() as u32),
    {
        crate::budget::decoded_length(tokens,true,cap,body);
        if tokens.len()==1 {
            let id=tokens[0];
            assert(tokens =~= seq![id]);
            singleton_capacity(id,cap,144,body);
            assert(decoded(id)==Some(body.len()));
        }
        assert(seen(tokenizer::VOCABULARY,body.len()));
    }
    /// When the selected handler maps a decoder error to an empty response, the
    /// same public set covers the resulting body length on every return.
    pub proof fn covers_result(&self,tokens:Seq<u32>,cap:nat)
        requires self.valid(),crate::budget::table_bound(),tokens.len()<=1,
        ensures match d::decode_model(tokens,true,cap) {
            Ok(body)=>body.len()<=144 && self.lengths().contains(body.len() as u32),
            Err(_)=>self.lengths().contains(0),
        },
    {
        match d::decode_model(tokens,true,cap) {
            Ok(body)=>self.covers(tokens,cap,body),
            Err(_)=>{assert(self.lengths()[0]==0);}
        }
    }

}
}
