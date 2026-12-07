//! Qualified history reconstruction for every credited matched graph path.
use vstd::prelude::*;

verus! {

pub type Journal<A,R> = Seq<(A,R)>;
pub type Project<R,P> = spec_fn(R) -> Option<P>;
pub type Test<A,R> = spec_fn(Journal<A,R>) -> Option<bool>;

#[verifier::reject_recursive_types(R)]
pub enum Arrival<R> {
    Initial,
    Returned(R,R),
    SilentStop,
}

#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(P)]
pub struct Trace<A,R,P> {
    pub deployed: Journal<A,R>,
    pub modeled: Journal<A,R>,
    pub public: Journal<A,P>,
}

#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(P)]
pub struct Node<A,R,P> {
    pub trace: Trace<A,R,P>,
    pub arrival: Arrival<R>,
    pub stopped: bool,
    pub deployed_vote: bool,
    pub modeled_vote: bool,
}

pub type Law<K> = Seq<(K,nat)>;
pub type Pair<K> = (Law<K>,Law<K>);

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(P)]
pub struct Graph<K,A,R,P> {
    pub nodes: spec_fn(nat,K) -> Option<Node<A,R,P>>,
    pub initial: Option<Pair<K>>,
    pub kernels: spec_fn(nat,K,A) -> Option<Pair<K>>,
    pub allowed: spec_fn(Journal<A,P>,A) -> bool,
    pub project: Project<R,P>,
    pub test: Test<A,R>,
    pub initial_public: Journal<A,P>,
    pub fuel: nat,
}

pub open spec fn positive<K>(law:Law<K>,key:K) -> bool {
    exists|i:int| 0<=i<law.len() && (#[trigger] law[i]).0==key && law[i].1>0
}

pub open spec fn common<K>(pair:Option<Pair<K>>,key:K) -> bool {
    match pair {
        Some((deployed,modeled)) => positive(deployed,key) && positive(modeled,key),
        None => false,
    }
}

pub open spec fn projects<A,R,P>(project:Project<R,P>,full:Journal<A,R>,public:Journal<A,P>) -> bool {
    &&& full.len()==public.len()
    &&& forall|i:int| 0<=i<full.len() ==> ({
        let entry=#[trigger] full[i];
        public[i].0==entry.0 && project(entry.1)==Some(public[i].1)
    })
}

proof fn append_projects<A,R,P>(project:Project<R,P>,full:Journal<A,R>,public:Journal<A,P>,a:A,r:R,p:P)
    requires projects(project,full,public), project(r)==Some(p),
    ensures projects(project,full.push((a,r)),public.push((a,p))),
{
    let next=full.push((a,r));
    let visible=public.push((a,p));
    assert forall|i:int| 0<=i<next.len() implies ({
        let entry=#[trigger] next[i];
        visible[i].0==entry.0 && project(entry.1)==Some(visible[i].1)
    }) by {
        if i<full.len() {
            assert(next[i]==full[i] && visible[i]==public[i]);
        } else {
            assert(i==full.len() && visible[i]==(a,p) && next[i]==(a,r));
        }
    }
}

pub open spec fn known_ballots<A,R,P>(test:Test<A,R>,node:Node<A,R,P>) -> bool {
    test(node.trace.deployed)==Some(node.deployed_vote)
        && test(node.trace.modeled)==Some(node.modeled_vote)
}

pub open spec fn known_agreement<A,R,P>(test:Test<A,R>,trace:Trace<A,R,P>) -> bool {
    match (test(trace.deployed),test(trace.modeled)) {
        (Some(left),Some(right)) => left==right,
        _ => false,
    }
}

pub proof fn unknown_ballot_earns_no_agreement<A,R,P>(test:Test<A,R>,trace:Trace<A,R,P>)
    requires test(trace.deployed).is_none() || test(trace.modeled).is_none(),
    ensures !known_agreement(test,trace),
{}

pub open spec fn edge_holds<A,R,P>(project:Project<R,P>,parent:Node<A,R,P>,action:A,child:Node<A,R,P>) -> bool {
    match child.arrival {
        Arrival::Initial=>false,
        Arrival::SilentStop=>child.stopped && child.trace==parent.trace,
        Arrival::Returned(deployed,modeled)=>{
            let d=project(deployed);
            let m=project(modeled);
            &&& d.is_some() && m.is_some()
            &&& child.trace.deployed==parent.trace.deployed.push((action,deployed))
            &&& child.trace.modeled==parent.trace.modeled.push((action,modeled))
            &&& child.trace.public==parent.trace.public.push((action,d.unwrap()))
            &&& child.trace.public==parent.trace.public.push((action,m.unwrap()))
        },
    }
}

// Whether a positive matched edge can be followed. A wholly unknown kernel
// or one-sided outcome never supplies a credited child.
pub open spec fn credited_edge<K,A,R,P>(g:Graph<K,A,R,P>,depth:nat,key:K,action:A,child:K) -> bool {
    &&& depth<g.fuel
    &&& (g.nodes)(depth,key).is_some()
    &&& !(g.nodes)(depth,key).unwrap().stopped
    &&& (g.allowed)((g.nodes)(depth,key).unwrap().trace.public,action)
    &&& common((g.kernels)(depth,key,action),child)
}

pub open spec fn checked_node<K,A,R,P>(g:Graph<K,A,R,P>,depth:nat,key:K) -> bool {
    let record=(g.nodes)(depth,key);
    &&& record.is_some()
    &&& known_ballots(g.test,record.unwrap())
    &&& depth==0 ==> record.unwrap().arrival is Initial && record.unwrap().trace.public==g.initial_public
    &&& depth>0 ==> !(record.unwrap().arrival is Initial)
}

pub open spec fn checked_link<K,A,R,P>(g:Graph<K,A,R,P>,depth:nat,key:K,action:A,child:K) -> bool {
    let next=(g.nodes)(depth+1,child);
    next.is_some() && edge_holds(g.project,(g.nodes)(depth,key).unwrap(),action,next.unwrap())
}

// The checked local recurrence and exact graph closure are model premises.
// Content-address correspondence supplies the typed journals behind the
// checked history names.
pub open spec fn checked_graph<K,A,R,P>(g:Graph<K,A,R,P>) -> bool {
    &&& forall|key:K| #[trigger] common(g.initial,key) ==> (g.nodes)(0,key).is_some()
    &&& forall|n:nat,key:K| n<=g.fuel && (#[trigger] (g.nodes)(n,key)).is_some() ==> checked_node(g,n,key)
    &&& forall|n:nat,key:K,action:A,child:K| #[trigger] credited_edge(g,n,key,action,child)
        ==> checked_link(g,n,key,action,child)
}

// Both independently supplied full initial journals must project to the
// already selected common initial public journal.
pub open spec fn initial_projection<K,A,R,P>(g:Graph<K,A,R,P>) -> bool {
    forall|key:K| #[trigger] common(g.initial,key) ==> ({
        let root=(g.nodes)(0,key).unwrap().trace;
        projects(g.project,root.deployed,g.initial_public)
            && projects(g.project,root.modeled,g.initial_public)
    })
}

pub proof fn edge_projects<A,R,P>(project:Project<R,P>,parent:Node<A,R,P>,action:A,child:Node<A,R,P>)
    requires edge_holds(project,parent,action,child),
        projects(project,parent.trace.deployed,parent.trace.public),
        projects(project,parent.trace.modeled,parent.trace.public),
    ensures projects(project,child.trace.deployed,child.trace.public),
        projects(project,child.trace.modeled,child.trace.public),
        child.arrival is SilentStop ==> child.stopped && child.trace==parent.trace,
        match child.arrival {
            Arrival::Returned(d,m)=>project(d).is_some() && project(d)==project(m),
            _=>true,
        },
{
    if let Arrival::Returned(d,m)=child.arrival {
        let pd=project(d).unwrap();
        let pm=project(m).unwrap();
        append_projects(project,parent.trace.deployed,parent.trace.public,action,d,pd);
        append_projects(project,parent.trace.modeled,parent.trace.public,action,m,pm);
        assert(child.trace.public.last()==(action,pd));
        assert(child.trace.public.last()==(action,pm));
    }
}

pub open spec fn advance<A,R,P>(project:Project<R,P>,trace:Trace<A,R,P>,action:A,arrival:Arrival<R>) -> Trace<A,R,P> {
    match arrival {
        Arrival::Returned(deployed,modeled) => Trace {
            deployed: trace.deployed.push((action,deployed)),
            modeled: trace.modeled.push((action,modeled)),
            public: trace.public.push((action,project(deployed).unwrap())),
        },
        _ => trace,
    }
}

pub proof fn edge_reconstructs<A,R,P>(project:Project<R,P>,parent:Node<A,R,P>,action:A,child:Node<A,R,P>)
    requires edge_holds(project,parent,action,child),
    ensures advance(project,parent.trace,action,child.arrival)==child.trace,
{}

// A single stored child must satisfy every incoming authorized edge.
// Each edge reconstructs both stored journals and the public view.
pub proof fn every_predecessor_uses_the_same_child<K,A,R,P>(g:Graph<K,A,R,P>,depth:nat,
    x:K,x_action:A,y:K,y_action:A,child_key:K,
)
    requires checked_graph(g), credited_edge(g,depth,x,x_action,child_key),
        credited_edge(g,depth,y,y_action,child_key),
    ensures ({
        let a=(g.nodes)(depth,x).unwrap();
        let b=(g.nodes)(depth,y).unwrap();
        let child=(g.nodes)(depth+1,child_key).unwrap();
        &&& (g.nodes)(depth+1,child_key).is_some()
        &&& advance(g.project,a.trace,x_action,child.arrival)==child.trace
        &&& advance(g.project,b.trace,y_action,child.arrival)==child.trace
        &&& known_ballots(g.test,child)
    }),
{
    assert(checked_link(g,depth,x,x_action,child_key));
    assert(checked_link(g,depth,y,y_action,child_key));
    let child=(g.nodes)(depth+1,child_key).unwrap();
    edge_reconstructs(g.project,(g.nodes)(depth,x).unwrap(),x_action,child);
    edge_reconstructs(g.project,(g.nodes)(depth,y).unwrap(),y_action,child);
}

pub open spec fn at<K,A>(root:K,hops:Seq<(A,K)>,depth:nat) -> K {
    if depth==0 {root} else {hops[(depth-1) as int].1}
}

pub open spec fn valid_path<K,A,R,P>(g:Graph<K,A,R,P>,root:K,hops:Seq<(A,K)>) -> bool {
    &&& hops.len()<=g.fuel
    &&& common(g.initial,root)
    &&& forall|i:nat| i<hops.len() ==> ({
        let edge=#[trigger] hops[i as int];
        credited_edge(g,i,at(root,hops,i),edge.0,edge.1)
    })
}

pub open spec fn reconstructed<K,A,R,P>(g:Graph<K,A,R,P>,root:K,hops:Seq<(A,K)>,depth:nat) -> Trace<A,R,P>
    decreases depth,
{
    if depth==0 {
        (g.nodes)(0,root).unwrap().trace
    } else {
        let i=(depth-1) as nat;
        let child=(g.nodes)(depth,at(root,hops,depth)).unwrap();
        advance(g.project,reconstructed(g,root,hops,i),hops[i as int].0,child.arrival)
    }
}

pub open spec fn confirmed<K,A,R,P>(g:Graph<K,A,R,P>,root:K,hops:Seq<(A,K)>,depth:nat) -> bool {
    let node=(g.nodes)(depth,at(root,hops,depth)).unwrap();
    let trace=reconstructed(g,root,hops,depth);
    &&& (g.nodes)(depth,at(root,hops,depth)).is_some()
    &&& trace==node.trace
    &&& projects(g.project,trace.deployed,trace.public)
    &&& projects(g.project,trace.modeled,trace.public)
    &&& (g.test)(trace.deployed)==Some(node.deployed_vote)
    &&& (g.test)(trace.modeled)==Some(node.modeled_vote)
    &&& known_agreement(g.test,trace) == (node.deployed_vote==node.modeled_vote)
}

pub proof fn every_depth<K,A,R,P>(g:Graph<K,A,R,P>,root:K,hops:Seq<(A,K)>,depth:nat)
    requires initial_projection(g),checked_graph(g),valid_path(g,root,hops),depth<=hops.len(),
    ensures confirmed(g,root,hops,depth),
    decreases depth,
{
    if depth==0 {
        assert(common(g.initial,root));
        assert(checked_node(g,0,root));
    } else {
        let i=(depth-1) as nat;
        every_depth(g,root,hops,i);
        let key=at(root,hops,i);
        let edge=hops[i as int];
        let child=at(root,hops,depth);
        assert(child==edge.1);
        assert(credited_edge(g,i,key,edge.0,child));
        assert(checked_link(g,i,key,edge.0,child));
        let parent=(g.nodes)(i,key).unwrap();
        let next=(g.nodes)(depth,child).unwrap();
        edge_reconstructs(g.project,parent,edge.0,next);
        edge_projects(g.project,parent,edge.0,next);
        assert(checked_node(g,depth,child));
    }
}

pub proof fn every_credited_path<K,A,R,P>(g:Graph<K,A,R,P>,root:K,hops:Seq<(A,K)>)
    requires initial_projection(g),checked_graph(g),valid_path(g,root,hops),
    ensures forall|depth:nat| depth<=hops.len() ==> #[trigger] confirmed(g,root,hops,depth),
{
    assert forall|depth:nat| depth<=hops.len() implies #[trigger] confirmed(g,root,hops,depth) by {
        every_depth(g,root,hops,depth);
    }
}

}
