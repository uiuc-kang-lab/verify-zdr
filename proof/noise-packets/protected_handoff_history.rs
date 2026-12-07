// Keep only public handshake packets. The application journal itself stays ghost.
verus! {
pub type Answers = Seq<(Call,FirstFlight,Option<FirstFlight>)>;
pub open spec fn wire(f:FirstFlight)->Seq<u8>{f.key@ + f.tag@}
pub proof fn equal_wire(a:FirstFlight,b:FirstFlight)
    requires wire(a)==wire(b),
    ensures a==b,
{
    assert(wire(a).take(32) =~= a.key@);
    assert(wire(b).take(32) =~= b.key@);
    assert(wire(a).skip(32) =~= a.tag@);
    assert(wire(b).skip(32) =~= b.tag@);
    assert(a.key =~= b.key && a.tag =~= b.tag);
}
pub open spec fn projected<R:crate::SecondReply>(r:Option<R>)->Option<FirstFlight> {
    match r { Some(x)=>Some(x.packet()),None=>None }
}
pub open spec fn answers<R:crate::SecondReply>(xs:Seq<(Call,FirstFlight,Option<R>)>)->Answers {
    xs.map(|i:int,r:(Call,FirstFlight,Option<R>)| (r.0,r.1,projected(r.2)))
}
pub open spec fn finished(xs:Seq<(Call,In,Out)>)->Seq<(Call,FirstFlight)>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {
        let row=xs.last();
        let before=finished(xs.drop_last());
        match (row.1,row.2) { (In::Finish(p),Out::FinishOk)=>before.push((row.0,p)),_=>before }
    }
}

pub open spec fn unique_origin(xs:Seq<(Call,FirstFlight)>,a:usize,c:usize,f:FirstFlight)->bool {
    &&& xs.contains((Call{channel:Input::InitiatorFirst,context:c,session:a},f))
    &&& forall|i:int| 0<=i<xs.len() && #[trigger] xs[i].0.context==c && xs[i].1==f ==> xs[i].0.session==a
}
pub open spec fn source<R:crate::SecondReply>(xs:Seq<(Call,FirstFlight)>,rs:Seq<(Call,FirstFlight,Option<R>)>,
    apps:Seq<(Call,In,Out)>,a:usize,c:usize,f:FirstFlight,s:FirstFlight)->bool {
    &&& unique_origin(xs,a,c,f)
    &&& answers(rs).contains((Call{channel:Input::ResponderFlight,context:c,session:0},f,Some(s)))
    &&& apps.contains((Call{channel:Input::InitiatorFinish,context:c,session:a},In::Finish(s),Out::FinishOk))
}

pub(crate) fn equal_flight(a:FirstFlight,b:FirstFlight)->(same:bool)
    ensures same==(a==b),
{
    if !same_class(&a.key,&b.key) { return false; }
    let mut i=0;
    while i<16
        invariant i<=16, forall|j:int| 0<=j<i ==> #[trigger] a.tag@[j]==b.tag@[j],
        decreases 16-i,
    {
        if a.tag[i]!=b.tag[i] {return false;}
        i+=1;
    }
    assert(a.tag@ =~= b.tag@);
    assert(a.key =~= b.key && a.tag =~= b.tag);
    true
}

proof fn finish_contains(xs:Seq<(Call,In,Out)>,call:Call,p:FirstFlight)
    ensures finished(xs).contains((call,p))==xs.contains((call,In::Finish(p),Out::FinishOk)),
    decreases xs.len(),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    if xs.len()>0 {
        let head=xs.drop_last();
        let last=xs.last();
        assert(xs =~= head.push(last));
        finish_contains(head,call,p);
        match (last.1,last.2) {
            (In::Finish(f),Out::FinishOk)=>{assert(finished(xs)==finished(head).push((last.0,f)));},
            _=>{assert(finished(xs)==finished(head));},
        }
    }
}

impl<G:HandshakeOracle,P:PublicProjection> FlightHistory<G,P> {
    pub closed spec fn handoff_rows(&self)->nat {
        self.public_firsts@.len()+self.public_answers@.len()+self.public_finishes@.len()
    }
    pub proof fn handoff_storage_bound(&self)
        requires self.valid(),
        ensures self.handoff_rows()<=2*self.attempt_limit()+self.epoch_limit(),
    {
        self.storage_bound();
        self.driver.channel_cap(Input::ResponderFlight);
        self.driver.channel_cap(Input::InitiatorFinish);
        assert(answers(self.exchanges()).len()==self.exchanges().len());
    }
    pub(crate) fn matched_transcript(&self,a:usize,c:usize,f:FirstFlight,s:FirstFlight)->(found:bool)
        requires self.valid(),
        ensures found==source(self.outputs(),self.exchanges(),self.applications(),a,c,f,s),
    {
        let mut i=0;
        let mut origin=false;
        while i<self.public_firsts.len()
            invariant 0<=i<=self.public_firsts.len(),self.valid(),
                origin==(exists|k:int|0<=k<i && #[trigger] self.public_firsts@[k]==(Call{channel:Input::InitiatorFirst,context:c,session:a},f)),
                forall|k:int|0<=k<i && #[trigger] self.public_firsts@[k].0.context==c && self.public_firsts@[k].1==f
                    ==> self.public_firsts@[k].0.session==a,
            decreases self.public_firsts.len()-i,
        {
            let (call,packet)=self.public_firsts[i];
            if call.context==c && equal_flight(packet,f) {
                if call.session!=a {
                    assert(!unique_origin(self.outputs(),a,c,f));
                    return false;
                }
                if matches!(call.channel,Input::InitiatorFirst){origin=true;}
            }
            i+=1;
        }
        assert(origin==unique_origin(self.outputs(),a,c,f));
        if !origin {return false;}
        let resp=Call{channel:Input::ResponderFlight,context:c,session:0};
        let mut j=0;
        let mut reply=false;
        while j<self.public_answers.len()
            invariant j<=self.public_answers.len(),self.valid(),
                resp==(Call{channel:Input::ResponderFlight,context:c,session:0}),
                reply==(exists|k:int|0<=k<j && #[trigger] self.public_answers@[k]==(resp,f,Some(s))),
            decreases self.public_answers.len()-j,
        {
            let (call,peer,output)=self.public_answers[j];
            if matches!(call.channel,Input::ResponderFlight) && call.context==c && call.session==0 && equal_flight(peer,f) {
                if let Some(packet)=output {
                    if equal_flight(packet,s) {
                        assert(self.public_answers@[j as int]==(resp,f,Some(s)));
                        reply=true;
                    }
                }
            }
            j+=1;
        }
        assert(reply==answers(self.exchanges()).contains((resp,f,Some(s))));
        if !reply{return false;}
        let fin=Call{channel:Input::InitiatorFinish,context:c,session:a};
        proof{finish_contains(self.applications(),fin,s);}
        let mut k=0;
        while k<self.public_finishes.len()
            invariant k<=self.public_finishes.len(),self.valid(),
                unique_origin(self.outputs(),a,c,f),
                answers(self.exchanges()).contains((Call{channel:Input::ResponderFlight,context:c,session:0},f,Some(s))),
                finished(self.applications()).contains((fin,s))==self.applications().contains((fin,In::Finish(s),Out::FinishOk)),
                fin==(Call{channel:Input::InitiatorFinish,context:c,session:a}),
                forall|n:int|0<=n<k ==> #[trigger] self.public_finishes@[n]!=(fin,s),
            decreases self.public_finishes.len()-k,
        {
            let (call,packet)=self.public_finishes[k];
            if matches!(call.channel,Input::InitiatorFinish) && call.context==c && call.session==a && equal_flight(packet,s) {
                assert(self.public_finishes@[k as int]==(fin,s));
                return true;
            }
            k+=1;
        }
        false
    }
}
}
