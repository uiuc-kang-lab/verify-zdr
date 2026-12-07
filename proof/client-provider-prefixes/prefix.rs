use vstd::prelude::*;

verus! {

pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub mark: usize,
}

pub open spec fn legal(p: int, m: int) -> bool {
    0 <= p < 13 && 0 <= m < 13 && (m == 0 || (if m == 12 { p == 10 } else { p + 1 == m }))
}
pub open spec fn next(p: int, m: int) -> int { if m == 0 { p } else { m } }

pub open spec fn row_ok(table: Seq<[bool; 13]>, e: Edge) -> bool {
    &&& e.src < table.len() && e.dst < table.len() && e.mark < 13
    &&& forall|p: int| 0 <= p < 13 && #[trigger] table[e.src as int][p] ==>
        legal(p,e.mark as int) && table[e.dst as int][next(p,e.mark as int)]
}
pub open spec fn closed(table: Seq<[bool; 13]>, edges: Seq<Edge>, start: usize) -> bool {
    &&& start < table.len() && table[start as int][0]
    &&& forall|j: int| 0 <= j < edges.len() ==> row_ok(table, #[trigger] edges[j])
}

fn check_edge(table: &Vec<[bool; 13]>, e: &Edge) -> (ok: bool)
    ensures ok ==> row_ok(table@, *e),
{
    if e.src >= table.len() || e.dst >= table.len() || e.mark >= 13 { return false; }
    let mut p = 0usize;
    while p < 13
        invariant 0 <= p <= 13, e.src < table.len(), e.dst < table.len(), e.mark < 13,
            forall|j: int| 0 <= j < p && #[trigger] table@[e.src as int][j] ==>
                legal(j,e.mark as int) && table@[e.dst as int][next(j,e.mark as int)],
        decreases 13 - p,
    {
        if table[e.src][p] {
            let m = e.mark;
            if m != 0 && (if m == 12 { p != 10 } else { p + 1 != m }) { return false; }
            let dest = if m == 0 { p } else { m };
            if !table[e.dst][dest] { return false; }
        }
        p += 1;
    }
    true
}

pub fn certify(table: &Vec<[bool; 13]>, edges: &Vec<Edge>, start: usize) -> (ok: bool)
    ensures ok ==> closed(table@,edges@,start),
{
    if start >= table.len() || !table[start][0] { return false; }
    let mut i = 0usize;
    while i < edges.len()
        invariant i <= edges.len(), start < table.len(), table@[start as int][0],
            forall|j:int| 0 <= j < i ==> row_ok(table@, #[trigger] edges@[j]),
        decreases edges.len() - i,
    {
        if !check_edge(table,&edges[i]) { return false; }
        i += 1;
    }
    true
}

pub struct Cursor { pub pc: usize, pub phase: int }
pub struct Step { pub owner: nat, pub edge: nat }

pub open spec fn initial(owners: nat, start: usize) -> Seq<Cursor> {
    Seq::new(owners, |_:int| Cursor {pc:start,phase:0})
}
pub open spec fn represented(ts: Seq<[bool;13]>, w: Seq<Cursor>) -> bool {
    forall|j:int| 0 <= j < w.len() ==> {
        let c = #[trigger] w[j];
        c.pc < ts.len() && 0 <= c.phase < 13 && ts[c.pc as int][c.phase]
    }
}
pub open spec fn advance(w: Seq<Cursor>, who: nat, e: Edge) -> Seq<Cursor> {
    w.update(who as int,Cursor{pc:e.dst,phase:next(w[who as int].phase,e.mark as int)})
}
pub open spec fn walk(es: Seq<Edge>, w: Seq<Cursor>, steps: Seq<Step>) -> Option<Seq<Cursor>>
    decreases steps.len(),
{
    if steps.len()==0 { Some(w) } else {
        let s = steps.first();
        if s.owner >= w.len() || s.edge >= es.len() || w[s.owner as int].pc != es[s.edge as int].src {
            None
        } else { walk(es,advance(w,s.owner,es[s.edge as int]),steps.drop_first()) }
    }
}

pub open spec fn credit(p: int, mark: int) -> nat {
    if (if mark <= 10 { p >= mark } else { p == mark }) { 1 } else { 0 }
}
pub open spec fn total(w: Seq<Cursor>, mark: int) -> nat decreases w.len() {
    if w.len()==0 { 0 } else { total(w.drop_last(),mark) + credit(w.last().phase,mark) }
}
pub open spec fn issues(es: Seq<Edge>, xs: Seq<Step>, mark: int) -> nat decreases xs.len() {
    if xs.len()==0 { 0 } else {
        (if es[xs.first().edge as int].mark == mark {1nat} else {0nat}) + issues(es,xs.drop_first(),mark)
    }
}

proof fn change(w: Seq<Cursor>, j: int, new: Cursor, mark:int)
    requires 0<=j<w.len(),
    ensures total(w.update(j,new),mark)+credit(w[j].phase,mark)==total(w,mark)+credit(new.phase,mark),
    decreases w.len(),
{
    if j<w.len()-1 {
        assert(w.update(j,new).drop_last() =~= w.drop_last().update(j,new));
        change(w.drop_last(),j,new,mark);
    } else { assert(w.update(j,new).drop_last() =~= w.drop_last()); }
}

pub proof fn account(ts: Seq<[bool;13]>, es: Seq<Edge>, w: Seq<Cursor>, xs: Seq<Step>, start: usize, mark:int)
    requires closed(ts,es,start),represented(ts,w),1<=mark<=12,
    ensures walk(es,w,xs) matches Some(z) ==> (represented(ts,z) && z.len()==w.len()
        && total(z,mark) == total(w,mark)+issues(es,xs,mark)),
    decreases xs.len(),
{
    if xs.len()>0 {
        let s=xs.first();
        if s.owner<w.len() && s.edge<es.len() && w[s.owner as int].pc==es[s.edge as int].src {
            let e=es[s.edge as int]; let i=s.owner as int; let before=w[i].phase;
            let v=advance(w,s.owner,e); let after=v[i].phase;
            assert(row_ok(ts,e));
            assert(legal(before,e.mark as int) && ts[e.dst as int][after]);
            assert forall|j:int| 0<=j<v.len() implies {
                let c=#[trigger] v[j]; c.pc<ts.len() && 0<=c.phase<13 && ts[c.pc as int][c.phase]
            } by { if j!=i {assert(v[j]==w[j]);} }
            change(w,i,v[i],mark);
            assert(credit(after,mark)==credit(before,mark)+(if e.mark==mark {1nat} else {0nat}));
            account(ts,es,v,xs.drop_first(),start,mark);
        }
    }
}

proof fn empty_total(n:nat,start:usize,mark:int)
    requires 1<=mark<=12,
    ensures total(initial(n,start),mark)==0,
    decreases n,
{
    if n>0 {
        assert(initial(n,start).drop_last() =~= initial((n-1) as nat,start));
        empty_total((n-1) as nat,start,mark);
    }
}

pub open spec fn pending(w:Seq<Cursor>, issue:int, returned:int)->nat decreases w.len() {
    if w.len()==0 {0} else {pending(w.drop_last(),issue,returned) +
        if issue<=w.last().phase<returned {1nat} else {0nat}}
}
proof fn partition(w:Seq<Cursor>, issue:int, returned:int)
    requires 1<=issue<returned<=10,
    ensures total(w,issue)==total(w,returned)+pending(w,issue,returned),total(w,issue)<=w.len(),
    decreases w.len(),
{
    if w.len()>0 { partition(w.drop_last(),issue,returned); }
}

// Marks 1/5 and 6/10 are the two adapter boundaries. Marks 2/3 and 7/8
// are the numerical Snow method boundaries. All sessions can stop anywhere.
pub proof fn prefix_balance(ts:Seq<[bool;13]>, es:Seq<Edge>,start:usize,n:nat,xs:Seq<Step>,issue:int,returned:int)
    requires closed(ts,es,start),1<=issue<returned<=10,
    ensures walk(es,initial(n,start),xs) matches Some(z) ==>
        (issues(es,xs,issue)==issues(es,xs,returned)+pending(z,issue,returned) && issues(es,xs,issue)<=n),
{
    let w=initial(n,start);
    empty_total(n,start,issue); empty_total(n,start,returned);
    account(ts,es,w,xs,start,issue); account(ts,es,w,xs,start,returned);
    if let Some(z)=walk(es,w,xs) { partition(z,issue,returned); }
}

}
