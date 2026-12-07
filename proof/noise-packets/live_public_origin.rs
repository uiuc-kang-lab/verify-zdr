// Compile the public pre-receive filter and the admitted private journal in one
// scheduler. The public method takes only the application call index.
use first::flight_history as public_origin;

verus! {
// Past private inputs, past backend returns other than published sends, the
// current backend return, and every future event may be different.
pub proof fn public_prefix_suffices(left:Seq<(Call,In,Out)>,right:Seq<(Call,In,Out)>,i:int)
    requires 0<=i<left.len(),i<right.len(),left[i].0==right[i].0,
        public_origin::public_input(left[i].0,left[i].1)==public_origin::public_input(right[i].0,right[i].1),
        forall|j:int| 0<=j<i ==> #[trigger] public_origin::published(left[j])==public_origin::published(right[j]),
    ensures public_origin::at_receive(left,i)==public_origin::at_receive(right,i),
{
    assert(public_origin::public_sends(left).take(i) =~= public_origin::public_sends(right).take(i)) by {
        assert forall|j:int| 0<=j<i implies #[trigger] public_origin::public_sends(left)[j]==public_origin::public_sends(right)[j] by {
            assert(public_origin::published(left[j])==public_origin::published(right[j]));
        }
    }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest,X:ResidentPrimitives,A:Handler>
SharedConversations<G,P,H,X,A> where G::Reply:SecondReply {
    pub fn public_receive_origin(&self,index:usize)->(out:Option<public_origin::Origin>)
        requires self.valid(),
        ensures out==if index<self.machine().applications().len() {
            public_origin::at_receive(self.machine().applications(),index as int)
        } else {None},
    {
        self.scheduler.as_ref().unwrap().observed_origin(index)
    }

    pub proof fn classify_enrolled_open(&self,k:usize,request:bool,index:usize)
        requires self.valid(), k<self.entries().len(),
            confined_boundary::source_transport_handoff::primitive_laws::<X>(),
            self.entries()[k as int].live().sent(request).is_some(),
            self.entries()[k as int].live().opened(request).is_some(),
            self.entries()[k as int].live().opened(request).unwrap().pos==index,
        ensures ({
            let entry=self.entries()[k as int]; let j=entry.live();
            let s=j.sent(request).unwrap(); let o=j.opened(request).unwrap(); let key=j.key(request);
            let log=self.machine().applications(); let result=public_origin::at_receive(log,index as int);
            let exact=result==Some(public_origin::Origin::Unique(s.pos as usize));
            let alias=result==Some(public_origin::Origin::Ambiguous);
            &&& addressed_live(entry.addr().0,entry.addr().1,request,s,o) ==> {
                &&& result.is_some()
                &&& exact ==> s.wire==o.wire
                &&& !alias ==> (exact==(s.wire==o.wire))
                &&& exact && faithful_live_send::<X>(key,s) ==> o.record==s.named
                &&& !exact && !alias ==> different_accepted::<X>(key,s,o)
                &&& alias ==> exists|a:int,b:int| 0<=a<b<o.pos
                    && #[trigger] public_origin::candidate(public_origin::published(log[a]),o.call,o.wire)
                    && #[trigger] public_origin::candidate(public_origin::published(log[b]),o.call,o.wire)
            }
        }),
    {
        self.live_origin_at(k,request);
        let entry=self.entries()[k as int]; let j=entry.live();
        let s=j.sent(request).unwrap(); let o=j.opened(request).unwrap();
        let log=self.machine().applications();
        if addressed_live(entry.addr().0,entry.addr().1,request,s,o) {
            assert(public_origin::public_input(o.call,log[o.pos].1)==Some(o.wire));
            assert(public_origin::published(log[s.pos])==Some((s.call,s.wire)));
            assert(public_origin::peer(s.call,o.call));
            let tape=public_origin::public_sends(log).take(o.pos);
            assert(tape[s.pos]==public_origin::published(log[s.pos]));
            public_origin::unique_prior(tape,o.call,o.wire);
            match public_origin::scan(tape,o.call,o.wire) {
                public_origin::Origin::Missing=>{ assert(!public_origin::candidate(tape[s.pos],o.call,o.wire)); },
                public_origin::Origin::Unique(t)=>{
                    if t==s.pos {assert(public_origin::candidate(tape[s.pos],o.call,o.wire));}
                    else {assert(!public_origin::candidate(tape[s.pos],o.call,o.wire));}
                },
                public_origin::Origin::Ambiguous=>{
                    let (a,b)=choose|a:int,b:int| 0<=a<b<tape.len()
                        && public_origin::candidate(tape[a],o.call,o.wire)
                        && public_origin::candidate(tape[b],o.call,o.wire);
                    assert(tape[a]==public_origin::published(log[a]) && tape[b]==public_origin::published(log[b]));
                },
            }
        }
    }
}
}
