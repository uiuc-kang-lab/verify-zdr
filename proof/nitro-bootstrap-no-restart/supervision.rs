use vstd::prelude::*;
verus! {
pub struct Node {pub kind:u8,pub phases:u8,pub out:Vec<usize>}
pub open spec fn bit(n:Node,k:u8)->bool{n.phases & k != 0}
pub open spec fn allowed(n:Node)->bool{
    (!bit(n,1) || n.kind!=1) && (!bit(n,2) || (n.kind!=1 && n.kind!=3))
    && (!bit(n,4) || (n.kind!=1 && n.kind!=2 && n.kind!=4))
    && (!bit(n,8) || n.kind==0)
}
pub open spec fn row(g:Seq<Node>,i:int)->bool{
    allowed(g[i]) && (g[i].kind==1 ==> g[i].out.len()==1 && g[i].out@[0]<g.len() && bit(g[g[i].out@[0] as int],1)) && forall|j:int| 0<=j<g[i].out.len() ==> {
        let d=#[trigger]g[i].out@[j]; d<g.len() && (g[i].phases & g[d as int].phases)==g[i].phases}
}
pub open spec fn valid(g:Seq<Node>)->bool{forall|i:int| 0<=i<g.len() ==> #[trigger]row(g,i)}
pub fn certify(g:&[Node])->(ok:bool)
    ensures ok==valid(g@),
{
    let mut i=0;
    while i<g.len()
        invariant i<=g.len(),forall|j:int|0<=j<i ==> #[trigger]row(g@,j),
        decreases g.len()-i,
    {
        let n=&g[i];let m=n.phases;
        if (m&1!=0 && n.kind==1) || (m&2!=0 && (n.kind==1 || n.kind==3))
            || (m&4!=0 && (n.kind==1 || n.kind==2 || n.kind==4)) || (m&8!=0 && n.kind!=0) {
            assert(!row(g@,i as int));return false;
        }
        if n.kind==1 && (n.out.len()!=1 || n.out[0]>=g.len() || g[n.out[0]].phases & 1==0) {
            assert(!row(g@,i as int));return false;
        }
        let mut j=0;
        while j<n.out.len()
            invariant i<g.len(),n==g@[i as int],m==n.phases,j<=n.out.len(),
                forall|k:int|0<=k<j ==> {let d=#[trigger]n.out@[k];d<g.len() && (m & g@[d as int].phases)==m},
            decreases n.out.len()-j,
        {
            let d=n.out[j];
            if d>=g.len() || m & g[d].phases!=m {
                assert(g@[i as int].out@[j as int]==d);
                proof { if row(g@,i as int) {
                    assert(d<g.len() && (g@[i as int].phases & g@[d as int].phases)==g@[i as int].phases);
                } assert(!row(g@,i as int)); }
                return false;
            }
            j+=1;
        }
        assert(row(g@,i as int));i+=1;
    }
    true
}
pub open spec fn walk(g:Seq<Node>,path:Seq<usize>)->bool {
    (forall|i:int|0<=i<path.len() ==> #[trigger]path[i]<g.len()) &&
    (forall|i:int|0<=i<path.len()-1 ==> #[trigger]g[path[i] as int].out@.contains(path[i+1]))
}
// Closure applies to every finite prefix, even when other waitable processes
// keep returning or a libc/OS operation never returns.
pub proof fn retained(g:Seq<Node>,p:Seq<usize>,k:u8)
    requires valid(g),walk(g,p),p.len()>0,bit(g[p[0] as int],k),k==1 || k==2 || k==4 || k==8,
    ensures bit(g[p.last() as int],k),allowed(g[p.last() as int]),
    decreases p.len(),
{
    if p.len()>1 {
        let q=p.drop_last();assert(q[0]==p[0]);
        assert forall|i:int|0<=i<q.len() implies #[trigger]q[i]<g.len() by {assert(q[i]==p[i]);}
        assert forall|i:int|0<=i<q.len()-1 implies #[trigger]g[q[i] as int].out@.contains(q[i+1]) by {
            assert(q[i]==p[i] && q[i+1]==p[i+1]);
        }
        retained(g,q,k);let src=q.last();let dst=p.last();
        assert(src==p[p.len()-2] && dst==p[p.len()-1]);
        assert(g[p[p.len()-2] as int].out@.contains(p[(p.len()-2)+1]));
        assert(g[src as int].out@.contains(dst));let j=g[src as int].out@.index_of(dst);
        assert(row(g,src as int));assert((g[src as int].phases & g[dst as int].phases)==g[src as int].phases);
        let a=g[src as int].phases;let b=g[dst as int].phases;
        assert((b&k)!=0) by(bit_vector) requires a&b==a,a&k!=0;
    }else{assert(p.last()==p[0]);}
    assert(p.last()==p[p.len()-1]);assert(row(g,p.last() as int));
}
pub proof fn one_fork(g:Seq<Node>,p:Seq<usize>,i:int,j:int)
    requires valid(g),walk(g,p),0<=i<j<p.len(),g[p[i] as int].kind==1,
    ensures g[p[j] as int].kind!=1,
{
    let fork=g[p[i] as int];assert(row(g,p[i] as int));
    assert(fork.out@.contains(p[i+1]));
    let ix=fork.out@.index_of(p[i+1]);assert(ix==0);
    let q=p.subrange(i+1,j+1);
    assert(q[0]==p[i+1] && q.last()==p[j]);
    assert forall|k:int|0<=k<q.len() implies #[trigger]q[k]<g.len() by {assert(q[k]==p[i+1+k]);}
    assert forall|k:int|0<=k<q.len()-1 implies #[trigger]g[q[k] as int].out@.contains(q[k+1]) by {
        assert(q[k]==p[i+1+k] && q[k+1]==p[i+1+k+1]);
        assert(g[p[i+1+k] as int].out@.contains(p[(i+1+k)+1]));
    }
    retained(g,q,1);
}

}
