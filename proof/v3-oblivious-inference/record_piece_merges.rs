//! One record-wide round schedule for reductions separated by Qwen piece boundaries.
use confined_inference::tokenizer::verified_bpe::Merge;
#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::verified_bpe::{best, merged, reduced};
use vstd::prelude::*;

verus! {
pub type Pieces = Seq<Seq<u32>>;

pub open spec fn candidate(t:Seq<u32>)->Option<Merge> {
    if t.len()<2 {None} else {best(t,(t.len()-1) as nat)}
}

proof fn best_index(t:Seq<u32>,n:nat)
    requires n<t.len(),
    ensures match best(t,n) {None=>true,Some(m)=>0<=m.at<n},
    decreases n,
{
    reveal(best);
    if n>0 {best_index(t,(n-1) as nat);}
}

// Scan pieces in source order. Across pieces an equal rank selects the
// earlier piece; within a piece best already implements the leftmost tie.
pub open spec fn winner(s:Pieces)->Option<(int,Merge)> decreases s.len() {
    if s.len()==0 {None} else {
        let later=winner(s.drop_first());
        match (candidate(s[0]),later) {
            (None,None)=>None,
            (Some(m),None)=>Some((0,m)),
            (None,Some((i,m)))=>Some((i+1,m)),
            (Some(a),Some((i,b)))=>if a.rank<=b.rank {Some((0,a))} else {Some((i+1,b))},
        }
    }
}

pub open spec fn tokens(s:Pieces)->nat decreases s.len() {
    if s.len()==0 {0} else {s[0].len()+tokens(s.drop_first())}
}
pub open spec fn answers(s:Pieces)->Pieces {
    Seq::new(s.len(),|i:int| reduced(s[i]))
}

pub proof fn winner_sound(s:Pieces)
    ensures match winner(s) {
        Some((i,m))=>0<=i<s.len() && candidate(s[i])==Some(m) &&
            (forall|j:int| 0<=j<s.len() ==> match #[trigger] candidate(s[j]) {
                None=>true, Some(n)=>m.rank<=n.rank && (m.rank==n.rank ==> i<=j),
            }),
        None=>forall|j:int| 0<=j<s.len() ==> #[trigger] candidate(s[j]).is_none(),
    },
    decreases s.len(),
{
    if s.len()>0 {
        let tail=s.drop_first();
        winner_sound(tail);
        assert forall|j:int| 1<=j<s.len() implies #[trigger] candidate(s[j])==candidate(tail[j-1]) by {
            assert(s[j]==tail[j-1]);
        }
        if let Some((i,m))=winner(tail) {assert(tail[i]==s[i+1]);}
    }
}

pub open spec fn advance(s:Pieces)->Pieces {
    match winner(s) {
        None=>s,
        Some((i,m))=>s.update(i,merged(s[i],m.at,m.token)),
    }
}

proof fn update_tokens(s:Pieces,i:int,t:Seq<u32>)
    requires 0<=i<s.len(),
    ensures tokens(s.update(i,t))+s[i].len()==tokens(s)+t.len(),
    decreases s.len(),
{
    if i==0 {assert(s.update(i,t).drop_first() =~= s.drop_first());}
    else {
        update_tokens(s.drop_first(),i-1,t);
        assert(s.update(i,t).drop_first() =~= s.drop_first().update(i-1,t));
        assert(s.drop_first()[i-1]==s[i]);
    }
}

proof fn segment_fits(s:Pieces,i:int)
    requires 0<=i<s.len(),
    ensures s[i].len()<=tokens(s),
    decreases s.len(),
{
    if i>0 {segment_fits(s.drop_first(),i-1);assert(s.drop_first()[i-1]==s[i]);}
}

pub proof fn one_round(s:Pieces)
    ensures answers(advance(s))==answers(s),
        winner(s).is_some() ==> tokens(advance(s))+1==tokens(s) && tokens(s)>=2,
        winner(s).is_none() ==> answers(s)==s,
{
    winner_sound(s);
    match winner(s) {
        None=>{
            assert forall|i:int| 0<=i<s.len() implies #[trigger] answers(s)[i]==s[i] by {
                assert(candidate(s[i]).is_none());
                reveal(reduced);
            }
            assert(answers(s) =~= s);
        },
        Some((i,m))=>{
            let t=s[i]; let next=merged(t,m.at,m.token);
            best_index(t,(t.len()-1) as nat);
            assert(next.len()+1==t.len());
            update_tokens(s,i,next);
            segment_fits(s,i);
            reveal(reduced);
            assert(reduced(next)==reduced(t));
            assert(answers(advance(s)) =~= answers(s));
        },
    }
}

pub open spec fn rounds(s:Pieces,n:nat)->Pieces decreases n {
    if n==0 {s} else {rounds(advance(s),(n-1) as nat)}
}

pub proof fn record_schedule(s:Pieces,n:nat)
    requires tokens(s)<=n+1,
    ensures rounds(s,n)==answers(s),
    decreases n,
{
    one_round(s);
    if n>0 {
        if winner(s).is_some() {
            record_schedule(advance(s),(n-1) as nat);
        } else {
            idle(s,n);
        }
    }
}

proof fn idle(s:Pieces,n:nat)
    requires winner(s).is_none(),
    ensures rounds(s,n)==s,
    decreases n,
{
    if n>0 {idle(s,(n-1) as nat);}
}
}

#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::{verified_core::{pair_search,word_value},verified_tables::MERGES};

verus! {
pub type Offer=Option<(int,Merge)>;

pub open spec fn prefer(a:Offer,b:Offer)->Offer {
    match (a,b) {
        (Some((_,x)),Some((_,y)))=>if x.rank<=y.rank {a} else {b},
        (Some(_),None)=>a,
        _=>b,
    }
}
proof fn associative(a:Offer,b:Offer,c:Offer)
    ensures prefer(prefer(a,b),c)==prefer(a,prefer(b,c)),
{}

pub open spec fn fold(rows:Seq<Offer>)->Offer decreases rows.len() {
    if rows.len()==0 {None} else {prefer(fold(rows.drop_last()),rows.last())}
}
proof fn concat(a:Seq<Offer>,b:Seq<Offer>)
    ensures fold(a+b)==prefer(fold(a),fold(b)), decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}
    else {
        concat(a,b.drop_last());
        assert((a+b).drop_last() =~= a+b.drop_last());
        associative(fold(a),fold(b.drop_last()),b.last());
    }
}

pub open spec fn edge(t:Seq<u32>,group:int,i:int)->Offer {
    if i+1>=t.len() {None} else {
        match pair_search(MERGES@,4,t[i],t[i+1],0,MERGES@.len() as int/16) {
            None=>None, Some(k)=>{
                let r=word_value(MERGES@,k+2);
                if r<u32::MAX {Some((group,Merge{rank:r,at:i,token:word_value(MERGES@,k+3)}))} else {None}
            },
        }
    }
}
pub open spec fn offers(t:Seq<u32>,group:int,n:nat)->Seq<Offer> {
    Seq::new(n,|i:int| edge(t,group,i))
}
pub open spec fn tag(group:int,m:Option<Merge>)->Offer {
    match m {None=>None,Some(x)=>Some((group,x))}
}

proof fn local_offers(t:Seq<u32>,group:int,n:nat)
    requires n<t.len(),
    ensures fold(offers(t,group,n))==tag(group,best(t,n)),
        match best(t,n) {None=>true,Some(m)=>m.rank<u32::MAX},
    decreases n,
{
    reveal(best);
    if n>0 {
        let k=(n-1) as nat;
        local_offers(t,group,k);
        assert(offers(t,group,n).drop_last() =~= offers(t,group,k));
    }
}

pub open spec fn flat(s:Pieces,group:int)->Seq<Offer> decreases s.len() {
    if s.len()==0 { Seq::empty() } else {
        offers(s[0],group,s[0].len()) + flat(s.drop_first(),group+1)
    }
}
pub open spec fn shifted(w:Offer,offset:int)->Offer {
    match w {None=>None,Some((i,m))=>Some((i+offset,m))}
}
pub proof fn flat_selects(s:Pieces,group:int)
    ensures flat(s,group).len()==tokens(s),fold(flat(s,group))==shifted(winner(s),group),
    decreases s.len(),
{
    if s.len()>0 {
        let t=s[0]; let head=offers(t,group,t.len()); let tail=flat(s.drop_first(),group+1);
        flat_selects(s.drop_first(),group+1);
        if t.len()>0 {
            let k=(t.len()-1) as nat;
            local_offers(t,group,k);
            assert(head.drop_last() =~= offers(t,group,k));
            if k==0 {reveal(best);}
            assert(head.last().is_none());
        }
        assert(fold(head)==tag(group,candidate(t)));
        concat(head,tail);
    }
}

proof fn empty_rows(n:nat)
    ensures fold(Seq::new(n,|_:int| Option::<(int,Merge)>::None)).is_none(), decreases n,
{
    if n>0 {
        let rows=Seq::new(n,|_:int| Option::<(int,Merge)>::None);
        empty_rows((n-1) as nat);
        assert(rows.drop_last() =~= Seq::new((n-1) as nat,|_:int| Option::<(int,Merge)>::None));
    }
}
pub open spec fn padded(s:Pieces)->Seq<Offer> {
    flat(s,0)+Seq::new((261-tokens(s)) as nat,|_:int| None)
}
pub proof fn padded_selects(s:Pieces)
    requires tokens(s)<=261,
    ensures padded(s).len()==261,fold(padded(s))==winner(s),
{
    let pad=Seq::new((261-tokens(s)) as nat,|_:int| None);
    flat_selects(s,0); empty_rows((261-tokens(s)) as nat); concat(flat(s,0),pad);
}
}

verus! {
#[derive(Clone,Copy)]
pub struct PairRow { pub rank:u32, pub token:u32, pub internal:bool }

pub open spec fn rank(w:Offer)->u32 {
    match w { None=>u32::MAX, Some((_,m))=>m.rank }
}
pub open spec fn row_agrees(row:PairRow,w:Offer)->bool {
    match w {
        None=>!row.internal || row.rank==u32::MAX,
        Some((_,m))=>row.internal && row.rank==m.rank && row.rank<u32::MAX && row.token==m.token,
    }
}

#[inline(always)]
fn select_word(t:bool,yes:u32,no:u32)->(x:u32)
    ensures x==if t {yes} else {no},
{
    let mask=core::hint::black_box(0u32.wrapping_sub(t as u32));
    assert(mask==if t {u32::MAX} else {0u32});
    let x=no^((yes^no)&mask);
    assert(x==if t {yes} else {no}) by(bit_vector)
        requires x==no^((yes^no)&mask),mask==if t {u32::MAX} else {0u32};
    x
}

// The winner is identified by its physical row. No segment index or
// secret local index is used as a load address by the chooser.
#[inline(never)]
pub fn choose_row(rows:&[PairRow;261],Ghost(pieces):Ghost<Pieces>)->(out:(u32,u32,u32))
    requires tokens(pieces)<=261,
        forall|j:int| 0<=j<261 ==> row_agrees(#[trigger] rows@[j],padded(pieces)[j]),
    ensures match winner(pieces) {
        None=>out==(u32::MAX,261,0),
        Some((g,m))=>out.0==m.rank && out.0<u32::MAX && out.1<261 && out.2==m.token &&
            padded(pieces)[out.1 as int]==Some((g,m)),
    },
{
    let ghost data=padded(pieces);
    proof {padded_selects(pieces);}
    let mut r=u32::MAX;
    let mut pos=261u32;
    let mut tok=0u32;
    let mut i=0usize;
    while i<261
        invariant i<=261,data.len()==261,
            forall|j:int| 0<=j<261 ==> row_agrees(#[trigger] rows@[j],data[j]),
            match fold(data.take(i as int)) {
                None=>r==u32::MAX && pos==261 && tok==0,
                Some((g,m))=>pos<i && r==m.rank && r<u32::MAX && tok==m.token && data[pos as int]==Some((g,m)),
            },
        decreases 261-i,
    {
        let row=rows[i];
        let take=row.internal & (row.rank<r);
        proof {
            assert(row_agrees(row,data[i as int]));
            assert(data.take(i+1).drop_last() =~= data.take(i as int));
            assert(data.take(i+1).last()==data[i as int]);
        }
        r=select_word(take,row.rank,r);
        pos=select_word(take,i as u32,pos);
        tok=select_word(take,row.token,tok);
        i+=1;
    }
    assert(data.take(261) =~= data);
    (r,pos,tok)
}
}

verus! {
pub type Word=(int,u32);
pub open spec fn labelled(t:Seq<u32>,g:int)->Seq<Word> {
    Seq::new(t.len(),|j:int| (g,t[j]))
}
pub open spec fn packed(s:Pieces,g:int)->Seq<Word> decreases s.len() {
    if s.len()==0 {Seq::empty()} else {labelled(s[0],g)+packed(s.drop_first(),g+1)}
}
pub proof fn widths(s:Pieces,g:int)
    ensures packed(s,g).len()==tokens(s),
    decreases s.len(),
{
    if s.len()>0 {widths(s.drop_first(),g+1);}
}
pub open spec fn splice(v:Seq<Word>,p:int,w:Word)->Seq<Word> {
    v.take(p)+seq![w]+v.skip(p+2)
}

proof fn splice_prefix(a:Seq<Word>,b:Seq<Word>,p:int,w:Word)
    requires 0<=p,p+2<=b.len(),
    ensures splice(a+b,a.len()+p,w)==a+splice(b,p,w),
{
    assert((a+b).take(a.len()+p) =~= a+b.take(p));
    assert((a+b).skip(a.len()+p+2) =~= b.skip(p+2));
    assert(splice(a+b,a.len()+p,w) =~= a+splice(b,p,w));
}
proof fn splice_suffix(a:Seq<Word>,b:Seq<Word>,p:int,w:Word)
    requires 0<=p,p+2<=a.len(),
    ensures splice(a+b,p,w)==splice(a,p,w)+b,
{
    assert((a+b).take(p) =~= a.take(p));
    assert((a+b).skip(p+2) =~= a.skip(p+2)+b);
    assert(splice(a+b,p,w) =~= splice(a,p,w)+b);
}

// A physical row carrying a live offer has its successor in the same
// piece. Replacing those two adjacent rows realizes that piece's merge.
pub proof fn physical_merge(s:Pieces,g:int,p:int,k:int,m:Merge)
    requires 0<=p<flat(s,g).len(),flat(s,g)[p]==Some((k,m)),
    ensures 0<=k-g<s.len(),p+2<=packed(s,g).len(),
        packed(s,g)[p]==(k,s[k-g][m.at]),packed(s,g)[p+1].0==k,
        packed(s.update(k-g,merged(s[k-g],m.at,m.token)),g)==splice(packed(s,g),p,(k,m.token)),
    decreases s.len(),
{
    let t=s[0]; let h=labelled(t,g); let tail=s.drop_first();
    if p<t.len() {
        assert(flat(s,g)[p]==edge(t,g,p));
        assert(k==g && m.at==p && p+2<=t.len());
        assert(labelled(merged(t,p,m.token),g) =~= splice(h,p,(g,m.token)));
        assert(s.update(0,merged(t,p,m.token)).drop_first() =~= tail);
        splice_suffix(h,packed(tail,g+1),p,(g,m.token));
    } else {
        let q=p-t.len();
        assert(flat(tail,g+1)[q]==Some((k,m)));
        physical_merge(tail,g+1,q,k,m);
        let i=k-g-1;
        assert(s[k-g]==tail[i]);
        assert(s.update(k-g,merged(s[k-g],m.at,m.token)).drop_first() =~=
            tail.update(i,merged(tail[i],m.at,m.token)));
        splice_prefix(h,packed(tail,g+1),q,(k,m.token));
    }
}

pub open spec fn storage(s:Pieces)->Seq<Word> {
    packed(s,0)+Seq::new((261-tokens(s)) as nat,|_:int| (261int,0u32))
}

pub proof fn chosen_storage(s:Pieces,p:int,k:int,m:Merge)
    requires tokens(s)<=261,0<=p<261,winner(s)==Some((k,m)),padded(s)[p]==Some((k,m)),
    ensures p+2<=tokens(s),storage(s)[p].0==k,
        storage(advance(s))==splice(storage(s),p,(k,m.token)).push((261int,0u32)),
{
    widths(s,0); flat_selects(s,0);
    let pad=Seq::new((261-tokens(s)) as nat,|_:int| Option::<(int,Merge)>::None);
    if p>=tokens(s) {assert(padded(s)[p]==pad[p-tokens(s)]);}
    assert(flat(s,0)[p]==Some((k,m)));
    physical_merge(s,0,p,k,m); one_round(s);
    let empty=Seq::new((261-tokens(s)) as nat,|_:int| (261int,0u32));
    splice_suffix(packed(s,0),empty,p,(k,m.token));
    assert(Seq::new((261-tokens(advance(s))) as nat,|_:int| (261int,0u32)) =~= empty.push((261int,0u32)));
    assert(storage(advance(s)) =~= splice(storage(s),p,(k,m.token)).push((261int,0u32)));
}
}

verus! {
#[derive(Clone,Copy)]
pub struct Slot { pub group:u32, pub token:u32 }
pub open spec fn word(v:Slot)->Word {(v.group as int,v.token)}
pub open spec fn represents(slots:&[Slot;262],s:Pieces)->bool {
    tokens(s)<=261 && word(slots@[261])==(261int,0u32) &&
    forall|j:int| 0<=j<261 ==> word(#[trigger] slots@[j])==storage(s)[j]
}

pub open spec fn updated(old:Seq<Slot>,j:int,p:u32,token:u32)->Word {
    if j==p && p<261 {(old[j].group as int,token)}
    else if j>p {word(old[j+1])} else {word(old[j])}
}

#[inline(never)]
pub fn compact(slots:&mut [Slot;262],p:u32,new_token:u32)
    requires p<=261,
    ensures final(slots)@[261]==old(slots)@[261],
        forall|j:int| 0<=j<261 ==> word(#[trigger] final(slots)@[j])==updated(old(slots)@,j,p,new_token),
{
    let mut i=0usize;
    while i<261
        invariant i<=261,
            forall|j:int| i<=j<262 ==> #[trigger] slots@[j]==old(slots)@[j],
            forall|j:int| 0<=j<i ==> word(#[trigger] slots@[j])==updated(old(slots)@,j,p,new_token),
        decreases 261-i,
    {
        let a=slots[i]; let b=slots[i+1];
        let shift=i>p as usize;
        let replace=i==p as usize;
        slots[i]=Slot{group:select_word(shift,b.group,a.group),
                      token:select_word(replace,new_token,select_word(shift,b.token,a.token))};
        i+=1;
    }
}

pub fn merge_once(slots:&mut [Slot;262],rows:&[PairRow;261],Ghost(s):Ghost<Pieces>)->(out:(u32,u32))
    requires represents(old(slots),s),
        forall|j:int| 0<=j<261 ==> row_agrees(#[trigger] rows@[j],padded(s)[j]),
    ensures represents(final(slots),advance(s)),out.0<=261,final(slots)@[261]==old(slots)@[261],
        forall|j:int| 0<=j<261 ==> word(#[trigger] final(slots)@[j])==updated(old(slots)@,j,out.0,out.1),
{
    let (_,p,v)=choose_row(rows,Ghost(s));
    compact(slots,p,v);
    proof {
        widths(s,0);one_round(s);
        if let Some((k,m))=winner(s) {
            chosen_storage(s,p as int,k,m);
            assert forall|j:int| 0<=j<261 implies word(#[trigger] slots@[j])==storage(advance(s))[j] by {
                assert(word(slots@[j])==updated(old(slots)@,j,p,v));
                if j<p {assert(storage(s).take(p as int)[j]==storage(s)[j]);}
                else if p<j<260 {
                    assert(storage(s).skip(p+2)[j-p-1]==storage(s)[j+1]);
                }
            }
        } else {
            assert forall|j:int| 0<=j<261 implies word(#[trigger] slots@[j])==storage(s)[j] by {
                assert(word(slots@[j])==updated(old(slots)@,j,p,v));
            }
        }
    }
    (p,v)
}
}

verus! {
pub open spec fn lookup(a:u32,b:u32)->(u32,u32) {
    match pair_search(MERGES@,4,a,b,0,151387) {
        None=>(u32::MAX,0),Some(k)=>(word_value(MERGES@,k+2),word_value(MERGES@,k+3)),
    }
}
pub open spec fn pair_row(a:Word,b:Word)->PairRow {
    let v=lookup(a.1,b.1);
    PairRow{rank:v.0,token:v.1,internal:a.0==b.0 && a.0<261}
}

proof fn groups(s:Pieces,g:int,p:int)
    requires 0<=p<tokens(s),
    ensures g<=packed(s,g)[p].0<g+s.len(),
    decreases s.len(),
{
    if p>=s[0].len() {
        groups(s.drop_first(),g+1,p-s[0].len());
        widths(s.drop_first(),g+1);
        assert(packed(s,g)[p]==packed(s.drop_first(),g+1)[p-s[0].len()]);
    }
}

proof fn adjacent_matches(s:Pieces,g:int,p:int,end:Word)
    requires 0<=p<tokens(s),0<=g,g+s.len()<=261,g+s.len()<=end.0,
    ensures row_agrees(pair_row(packed(s,g)[p],(packed(s,g).push(end))[p+1]),flat(s,g)[p]),
    decreases s.len(),
{
    widths(s,g); flat_selects(s,g);
    let t=s[0]; let tail=s.drop_first(); let q=p-t.len();
    widths(tail,g+1); flat_selects(tail,g+1);
    if p<t.len() {
        assert(flat(s,g)[p]==edge(t,g,p));
        assert(packed(s,g)[p]==(g,t[p]));
        if p+1<t.len() {assert(packed(s,g)[p+1]==(g,t[p+1]));}
        else if tokens(tail)>0 {
            groups(tail,g+1,0);
            assert(packed(s,g)[p+1]==packed(tail,g+1)[0]);
        }
    } else {
        adjacent_matches(tail,g+1,q,end);
        assert(packed(s,g)[p]==packed(tail,g+1)[q]);
        assert(packed(s,g).push(end)[p+1]==packed(tail,g+1).push(end)[q+1]);
        assert(flat(s,g)[p]==flat(tail,g+1)[q]);
    }
}

pub proof fn cached_row(slots:&[Slot;262],s:Pieces,j:int)
    requires represents(slots,s),s.len()<=261,0<=j<261,
    ensures row_agrees(pair_row(word(slots@[j]),word(slots@[j+1])),padded(s)[j]),
{
    widths(s,0);flat_selects(s,0);
    if j<tokens(s) {
        adjacent_matches(s,0,j,(261,0));
        assert(padded(s)[j]==flat(s,0)[j]);
        assert(word(slots@[j])==packed(s,0)[j]);
        assert(word(slots@[j+1])==packed(s,0).push((261,0))[j+1]);
    } else {
        assert(word(slots@[j])==(261int,0u32));
        assert(padded(s)[j].is_none());
    }
}
}

verus! {
pub trait PairTable {
    fn get(&self,a:u32,b:u32)->(v:(u32,u32))
        ensures v==lookup(a,b);
}

pub open spec fn internal(a:Slot,b:Slot)->bool {a.group==b.group && a.group<261}
pub open spec fn correct(row:PairRow,a:Slot,b:Slot)->bool {
    row.internal==internal(a,b) && (row.internal ==> (row.rank,row.token)==lookup(a.token,b.token))
}
pub open spec fn ready(rows:&[PairRow;261],slots:&[Slot;262])->bool {
    forall|j:int| 0<=j<261 ==> correct(#[trigger] rows@[j],slots@[j],slots@[j+1])
}

proof fn ready_offers(rows:&[PairRow;261],slots:&[Slot;262],s:Pieces)
    requires represents(slots,s),ready(rows,slots),s.len()<=261,
    ensures forall|j:int| 0<=j<261 ==> row_agrees(#[trigger] rows@[j],padded(s)[j]),
{
    assert forall|j:int| 0<=j<261 implies row_agrees(#[trigger] rows@[j],padded(s)[j]) by {
        cached_row(slots,s,j);
        assert(correct(rows@[j],slots@[j],slots@[j+1]));
    }
}

pub fn prepare<T:PairTable>(table:&T,slots:&[Slot;262],rows:&mut [PairRow;261])
    ensures ready(final(rows),slots),
{
    let mut i=0usize;
    while i<261
        invariant i<=261,forall|j:int| 0<=j<i ==> correct(#[trigger] rows@[j],slots@[j],slots@[j+1]),
        decreases 261-i,
    {
        let a=slots[i]; let b=slots[i+1];
        let v=table.get(a.token,b.token);
        rows[i]=PairRow{rank:v.0,token:v.1,internal:(a.group==b.group)&(a.group<261)};
        i+=1;
    }
}

#[inline(never)]
fn gather(slots:&[Slot;262],p:usize)->(v:u32)
    ensures v==if p<262 {slots@[p as int].token} else {0u32},
{
    let mut i=0usize;
    let mut out=0u32;
    while i<262
        invariant i<=262,out==if p<i {slots@[p as int].token} else {0u32},
        decreases 262-i,
    {
        out=select_word(i==p,slots[i].token,out); i+=1;
    }
    out
}

// After compaction, only edges p-1 and p can need a new table answer.
// All other live edges are preserved or shift by one. Slot 261 is always
// the padding sentinel. Issue both lookups on every round, including idle.
pub fn refresh<T:PairTable>(table:&T,slots:&[Slot;262],rows:&mut [PairRow;261],
    p:u32,v:u32,Ghost(before):Ghost<Seq<Slot>>)
    requires p<=261,before.len()==262,slots@[261]==before[261],before[261].group==261,
        forall|j:int| 0<=j<261 ==> word(#[trigger] slots@[j])==updated(before,j,p,v),
        forall|j:int| 0<=j<261 ==> correct(#[trigger] old(rows)@[j],before[j],before[j+1]),
    ensures ready(final(rows),slots),
{
    let index=p as usize;
    let prev=gather(slots,index.saturating_sub(1));
    let center=gather(slots,index);
    let next=gather(slots,index+1);
    let a=table.get(prev,center); let b=table.get(center,next);
    let mut i=0usize;
    while i<261
        invariant i<=261,p<=261,before.len()==262,slots@[261]==before[261],before[261].group==261,
            forall|j:int| 0<=j<261 ==> word(#[trigger] slots@[j])==updated(before,j,p,v),
            forall|j:int| i<=j<261 ==> correct(#[trigger] rows@[j],before[j],before[j+1]),
            forall|j:int| 0<=j<i ==> correct(#[trigger] rows@[j],slots@[j],slots@[j+1]),
            index==p, (index>0 ==> a==lookup(slots@[index-1].token,slots@[index as int].token)),
            index<261 ==> b==lookup(slots@[index as int].token,slots@[index+1].token),
        decreases 261-i,
    {
        let current=rows[i]; let shifted=rows[(i+1).min(260)];
        let l=slots[i]; let r=slots[i+1];
        let use_prev=(i+1==index)&(index<261);
        let use_next=i==index;
        let rank=select_word(use_prev,a.0,select_word(use_next,b.0,select_word(i>index,shifted.rank,current.rank)));
        let token=select_word(use_prev,a.1,select_word(use_next,b.1,select_word(i>index,shifted.token,current.token)));
        proof {
            assert(word(l)==updated(before,i as int,p,v));
            if i<260 {assert(word(r)==updated(before,i+1,p,v));}
            assert(correct(current,before[i as int],before[i+1]));
            if i<260 {assert(correct(shifted,before[i+1],before[i+2]));}
        }
        rows[i]=PairRow{rank,token,internal:(l.group==r.group)&(l.group<261)};
        i+=1;
    }
}
}

verus! {
// At most 261 occupied rows, plus the fixed lookahead sentinel. Boundaries
// are an input to this routine. Empty pieces may share a starting offset.
pub fn reduce_record<T:PairTable>(table:&T,slots:&mut [Slot;262],rows:&mut [PairRow;261],Ghost(input):Ghost<Pieces>)
    requires input.len()<=261,represents(old(slots),input),
    ensures represents(final(slots),answers(input)),ready(final(rows),final(slots)),
{
    prepare(table,slots,rows);
    let ghost mut state=input;
    let mut i=0usize;
    while i<260
        invariant i<=260,state.len()==input.len()<=261,
            represents(slots,state),ready(rows,slots),answers(state)==answers(input),
            winner(state).is_none() || tokens(state)+i<=261,
        decreases 260-i,
    {
        let ghost before=slots@;
        proof {ready_offers(rows,slots,state);}
        let (p,v)=merge_once(slots,rows,Ghost(state));
        refresh(table,slots,rows,p,v,Ghost(before));
        proof {
            one_round(state);
            state=advance(state);
        }
        i+=1;
    }
    proof {one_round(state);}
}
}

#[cfg(verus_keep_ghost)]
use confined_inference::tokenizer::{TokenizerError,verified_bpe::initial,
    verified_pieces::piece_model,verified_encode::{added_model,next_added,plain_tokens,
    plain_tokens_equation,encode_tokens,encode_tokens_equation}};

verus! {
pub open spec fn join_parts(head:Pieces,tail:Option<Pieces>)->Option<Pieces> {
    match tail {None=>None,Some(t)=>Some(head+t)}
}

pub open spec fn plain_parts(bytes:Seq<u8>)->Option<Pieces> decreases bytes.len() {
    if bytes.len()==0 {Some(Seq::empty())} else {
        let n=piece_model(bytes);
        if n==0 || n>bytes.len() {None} else {
            join_parts(seq![initial(bytes.take(n as int))],plain_parts(bytes.skip(n as int)))
        }
    }
}

pub open spec fn partition(bytes:Seq<u8>)->Option<Pieces> decreases bytes.len() {
    if bytes.len()==0 {Some(Seq::empty())} else {
        match added_model(bytes) {
            Some((id,n))=>if n==0 || n>bytes.len() {None} else {
                join_parts(seq![seq![id]],partition(bytes.skip(n as int)))
            },
            None=>{
                let end=next_added(bytes,1);
                if end<=0 || end>bytes.len() {None} else {
                    match plain_parts(bytes.take(end)) {
                        None=>None, Some(p)=>join_parts(p,partition(bytes.skip(end))),
                    }
                }
            },
        }
    }
}

pub open spec fn ids(s:Pieces)->Seq<u32> decreases s.len() {
    if s.len()==0 {Seq::empty()} else {s[0]+ids(s.drop_first())}
}
proof fn joined(h:Pieces,t:Pieces)
    ensures tokens(h+t)==tokens(h)+tokens(t),
        ids(answers(h+t))==ids(answers(h))+ids(answers(t)),
    decreases h.len(),
{
    if h.len()==0 {assert(h+t =~= t); assert(answers(h).len()==0);}
    else {
        joined(h.drop_first(),t);
        assert((h+t).drop_first() =~= h.drop_first()+t);
        assert(answers(h).drop_first() =~= answers(h.drop_first()));
        assert(answers(h+t).drop_first() =~= answers((h+t).drop_first()));
        assert(h[0]==(h+t)[0]);
        assert(ids(answers(h+t)) =~= ids(answers(h))+ids(answers(t)));
    }
}

proof fn shrinks(t:Seq<u32>)
    ensures reduced(t).len()<=t.len(),
    decreases t.len(),
{
    reveal(reduced);
    if t.len()>1 {
        if let Some(m)=best(t,(t.len()-1) as nat) {
            best_index(t,(t.len()-1) as nat);
            shrinks(merged(t,m.at,m.token));
        }
    }
}

pub open spec fn exact(parts:Option<Pieces>,n:nat,result:Result<Seq<u32>,TokenizerError>)->bool {
    match parts {
        None=>result==Err(TokenizerError::InvalidToken),
        Some(p)=>p.len()<=tokens(p)<=n && ids(answers(p)).len()<=tokens(p) &&
                 result==Ok(ids(answers(p))),
    }
}

proof fn single(t:Seq<u32>)
    ensures tokens(seq![t])==t.len(),ids(answers(seq![t]))==reduced(t),
{
    reveal_with_fuel(tokens,2); reveal_with_fuel(ids,2);
    assert(seq![t][0]==t); assert(answers(seq![t])[0]==reduced(t));
    assert(seq![t].drop_first() =~= Seq::<Seq<u32>>::empty());
    assert(answers(seq![t]).drop_first() =~= Seq::<Seq<u32>>::empty());
    assert(ids(answers(seq![t])) =~= reduced(t));
}

pub proof fn plain_partition_exact(b:Seq<u8>,cap:nat)
    requires b.len()<=261,b.len()<=cap,
    ensures exact(plain_parts(b),b.len(),plain_tokens(b,261,cap)),
    decreases b.len(),
{
    plain_tokens_equation(b,261,cap);
    let n=piece_model(b);
    if b.len()>0 && 0<n<=b.len() {
        let t=initial(b.take(n as int)); let tail=b.skip(n as int);
        single(t);shrinks(t);
        plain_partition_exact(tail,(cap-reduced(t).len()) as nat);
        if let Some(p)=plain_parts(tail) {joined(seq![t],p);}
    }
}

pub proof fn partition_exact(b:Seq<u8>,cap:nat)
    requires b.len()<=261,b.len()<=cap,
    ensures exact(partition(b),b.len(),encode_tokens(b,261,cap)),
    decreases b.len(),
{
    encode_tokens_equation(b,261,cap);
    if b.len()>0 {
        match added_model(b) {
            Some((id,n))=>if 0<n<=b.len() {
                let tail=b.skip(n as int); let one=seq![id];
                single(one);reveal(reduced);
                partition_exact(tail,(cap-1) as nat);
                if let Some(p)=partition(tail) {joined(seq![one],p);}
            },
            None=>{
                let end=next_added(b,1);
                if 0<end<=b.len() {
                    let first=b.take(end); let tail=b.skip(end);
                    plain_partition_exact(first,cap);
                    if let Some(h)=plain_parts(first) {
                        partition_exact(tail,(cap-ids(answers(h)).len()) as nat);
                        if let Some(p)=partition(tail) {joined(h,p);}
                    }
                }
            },
        }
    }
}
}

verus! {
proof fn token_at(s:Pieces,g:int,j:int)
    requires 0<=j<tokens(s),
    ensures packed(s,g)[j].1==ids(s)[j],
    decreases s.len(),
{
    widths(s,g);ids_len(s);ids_len(s.drop_first());
    if j>=s[0].len() {
        let i=j-s[0].len();
        token_at(s.drop_first(),g+1,i);
        assert(packed(s,g)[j]==packed(s.drop_first(),g+1)[i]);
        assert(ids(s)[j]==ids(s.drop_first())[i]);
    }
}
proof fn ids_len(s:Pieces)
    ensures ids(s).len()==tokens(s),decreases s.len(),
{
    if s.len()>0 {ids_len(s.drop_first());}
}

// A fixed pass writes all 261 IDs, including a zero at each padding slot.
// Occupancy comes from the label; genuine vocabulary token zero is valid.
#[inline(never)]
pub fn write_ids(slots:&[Slot;262],out:&mut [u32;261],Ghost(s):Ghost<Pieces>)->(n:usize)
    requires represents(slots,s),s.len()<=261,
    ensures n==tokens(s),final(out)@.take(n as int)==ids(s),
        forall|j:int| n<=j<261 ==> #[trigger] final(out)@[j]==0,
{
    proof {widths(s,0);ids_len(s);}
    let mut i=0usize; let mut n=0usize;
    while i<261
        invariant represents(slots,s),s.len()<=261,packed(s,0).len()==tokens(s)==ids(s).len(),i<=261,n==if i<=tokens(s) {i as int} else {tokens(s) as int},
            forall|j:int| 0<=j<i ==> #[trigger] out@[j]==if j<tokens(s) {ids(s)[j]} else {0u32},
        decreases 261-i,
    {
        let x=slots[i];
        proof {
            assert(word(x)==storage(s)[i as int]);
            if i<tokens(s) {groups(s,0,i as int);token_at(s,0,i as int);}
            else {assert(word(x)==(261int,0u32));}
        }
        n+=(x.group<261) as usize;
        out[i]=x.token;
        i+=1;
    }
    assert(out@.take(n as int) =~= ids(s));
    n
}

pub fn encode_partition<T:PairTable>(table:&T,slots:&mut [Slot;262],rows:&mut [PairRow;261],
    out:&mut [u32;261],Ghost(b):Ghost<Seq<u8>>,Ghost(p):Ghost<Pieces>)->(n:usize)
    requires b.len()<=261,partition(b)==Some(p),represents(old(slots),p),
    ensures n<=261,encode_tokens(b,261,261)==Ok(final(out)@.take(n as int)),
        forall|j:int| n<=j<261 ==> #[trigger] final(out)@[j]==0,
{
    proof {partition_exact(b,261);}
    reduce_record(table,slots,rows,Ghost(p));
    write_ids(slots,out,Ghost(answers(p)))
}
}
