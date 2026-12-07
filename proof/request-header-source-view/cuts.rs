use vstd::prelude::*;
use confined_boundary::{effects,offer};
#[cfg(verus_keep_ghost)]
use crate::writer::{amount,framing,linked,Call};

verus! {
pub open spec fn header(n:u32)->Seq<u8>{offer::word_bytes((n+25) as u32)}
pub open spec fn width(lo:u32,hi:u32)->nat {
    if lo==hi {4} else if (lo+25)/256==(hi+25)/256 {3} else {2}
}
pub proof fn header_value(n:u32)
    requires n<=61440,
    ensures header(n)==seq![0u8,0u8,(((n+25)/256) as u8),(((n+25)%256) as u8)],
{
    let k=(n+25) as u32;
    assert(k<=61465);
    assert(((k>>24) as u8)==0 && ((k>>16) as u8)==0
        && (k>>8) == k/256u32 && (k%256u32) as u8 == k as u8) by(bit_vector)
        requires k<=61465u32;
}
pub proof fn optimal(lo:u32,n:u32,hi:u32)
    requires 8<=lo<=n<=hi<=61440,
    ensures header(n).take(width(lo,hi) as int)==header(lo).take(width(lo,hi) as int),
        width(lo,hi)<4 ==> header(lo)[width(lo,hi) as int]!=header(hi)[width(lo,hi) as int],
{
    header_value(lo);header_value(hi);header_value(n);
    let a=(lo+25) as int;let b=(hi+25) as int;let mid=(n+25) as int;
    assert(a/256<=mid/256<=b/256);
    assert(0<=a/256<=240 && 0<=b/256<=240 && 0<=mid/256<=240);
    if a/256==b/256 && a!=b {assert(a%256!=b%256);}
    assert(header(n).take(width(lo,hi) as int) =~= header(lo).take(width(lo,hi) as int));
}

// A public interval and the number of header bytes the observer needs on
// this particular cut. The operation releases exactly the forced prefix.
pub fn forced(lo:u32,hi:u32,cut:usize)->(out:Vec<u8>)
    requires 8<=lo<=hi<=61440,cut<=4,
    ensures out.len()==if cut<width(lo,hi){cut as nat}else{width(lo,hi)},
        forall|n:u32| lo<=n<=hi ==> out@==#[trigger] header(n).take(out.len() as int),
{
    let mut lower=[0u8;4];
    offer::write_word(&mut lower,0,lo+25);
    assert(lower@.subrange(0,4) =~= lower@);
    let matched=if lo==hi {4usize} else if (lo+25)/256==(hi+25)/256 {3usize} else {2usize};
    let size=if cut<matched {cut}else{matched};
    let mut out=Vec::new();
    let mut i=0usize;
    while i<size
        invariant i<=size<=4, out@==lower@.take(i as int),out.len()==i,
        decreases size-i,
    {out.push(lower[i]);i+=1;assert(out@ =~= lower@.take(i as int));}
    assert forall|n:u32| lo<=n<=hi implies out@==#[trigger] header(n).take(out.len() as int) by {
        optimal(lo,n,hi);
        assert(header(n).take(size as int) =~= header(lo).take(size as int));
    }
    out
}

pub open spec fn span(h:Seq<Call>,base:nat)->bool {
    forall|j:int| 0<=j<h.len() ==> #[trigger] h[j].at==if j==0{base}else{h[j-1].at+h[j-1].accepted.len()}
}
pub proof fn suffix(original:Seq<Call>,older:Seq<Call>,initial:nat,base:nat,end:nat)
    requires linked(original,initial,end),linked(older,initial,base),older.is_prefix_of(original),
    ensures span(original.skip(older.len() as int),base),
{
    let h=original.skip(older.len() as int);
    assert forall|j:int| 0<=j<h.len() implies #[trigger] h[j].at==if j==0{base}else{h[j-1].at+h[j-1].accepted.len()} by {
        let k=older.len()+j;
        assert(h[j]==original[k]);
        if k>0 {assert(original[k].at==original[k-1].at+original[k-1].accepted.len());}
        if j==0 && older.len()>0 {assert(older.last()==original[k-1]);}
    }
}
pub open spec fn row(h:Seq<Call>,ct:Seq<u8>,base:nat)->bool {
    &&& span(h,base)
    &&& forall|j:int| 0<=j<h.len() ==> #[trigger] framing(ct,base,h[j])
}

// Derive equality of the attempted header counts from earlier return
// classes alone. The two histories may start at different archive offsets.
pub proof fn position(left:Seq<Call>,right:Seq<Call>,l:nat,r:nat,k:int)
    requires span(left,l),span(right,r),0<=k<left.len(),k<right.len(),
        forall|j:int| 0<=j<k ==> #[trigger] left[j].accepted.len()==right[j].accepted.len(),
    ensures left[k].at-l==right[k].at-r,
    decreases k,
{
    if k>0 {
        position(left,right,l,r,k-1);
        assert(left[k].at==left[k-1].at+left[k-1].accepted.len());
        assert(right[k].at==right[k-1].at+right[k-1].accepted.len());
    } else {assert(left[0].at==l && right[0].at==r);}
}
pub proof fn raw_deadline(left:Seq<Call>,right:Seq<Call>,a:Seq<u8>,b:Seq<u8>,l:nat,r:nat,k:int)
    requires row(left,a,l),row(right,b,r),0<=k<left.len(),k<right.len(),
        forall|j:int| 0<=j<k ==> #[trigger] left[j].result==right[j].result,
    ensures left[k].at-l==right[k].at-r,
        left[k].at<l+4 ==> left[k].demand==right[k].demand && left[k].demand==l+4-left[k].at
            && left[k].accepted==offer::word_bytes(a.len() as u32).subrange(left[k].at-l,left[k].at-l+amount(left[k].result))
            && right[k].accepted==offer::word_bytes(b.len() as u32).subrange(right[k].at-r,right[k].at-r+amount(right[k].result)),
{
    assert forall|j:int| 0<=j<k implies #[trigger] left[j].accepted.len()==right[j].accepted.len() by {
        assert(framing(a,l,left[j]) && framing(b,r,right[j]));
        assert(left[j].result==right[j].result);
    }
    position(left,right,l,r,k);
    assert(framing(a,l,left[k]) && framing(b,r,right[k]));

}

pub open spec fn third(x:u8,y:u8)->u32{(231+x as int*256+y as int) as u32}
pub proof fn family(x:u8,y:u8)
    requires x<32,
    ensures 8<=third(x,y)<=16392,
        header(third(x,y))==seq![0u8,0u8,(1+x) as u8,y],
{
    let n=third(x,y);
    header_value(n);
    assert((n+25)/256==1+x && (n+25)%256==y);
}

// Divide one uniform 13-bit draw into five and eight bits. For an
// independent guess, the accepted pairs are exactly its preimage.
pub open spec fn pass(x:u8,y:u8,k:int,g:Option<Seq<u8>>)->bool {
    g==Some(header(third(x,y)).take(k))
}
pub proof fn fibers(x:u8,y:u8,k:int,g:Option<Seq<u8>>)
    requires x<32,0<=k<=4,
    ensures pass(x,y,k,g)==(g.is_some() && g.unwrap().len()==k
        && (k<1 || g.unwrap()[0]==0) && (k<2 || g.unwrap()[1]==0)
        && (k<3 || g.unwrap()[2]==1+x) && (k<4 || g.unwrap()[3]==y)),
{
    family(x,y);
    if g.is_some() && g.unwrap().len()==k {
        assert((g.unwrap()==header(third(x,y)).take(k)) ==
            (forall|j:int| 0<=j<k ==> #[trigger] g.unwrap()[j]==header(third(x,y))[j])) by {
                if forall|j:int| 0<=j<k ==> g.unwrap()[j]==header(third(x,y))[j] {
                    assert(g.unwrap() =~= header(third(x,y)).take(k));
                }
            }
        assert forall|j:int| 0<=j<k && (k<1 || g.unwrap()[0]==0) && (k<2 || g.unwrap()[1]==0)
            && (k<3 || g.unwrap()[2]==1+x) && (k<4 || g.unwrap()[3]==y)
            implies #[trigger] g.unwrap()[j]==header(third(x,y))[j] by {
                assert(j==0 || j==1 || j==2 || j==3);
            }
    }
}
}
