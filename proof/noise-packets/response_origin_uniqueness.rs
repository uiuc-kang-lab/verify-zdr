// Appended to the executable scheduler containing the original public filter,
// the single-use application-call charging invariant and the enrollment table.
use first::flight_history as origins;
use origins::Origin;

verus! {

spec fn charged_lane(rows:origins::WireLog,i:int,ch:Input,lane:usize)->bool {
    rows[i].0.channel==ch && registry::lane(rows[i].0)==lane
}

proof fn counted(rows:origins::WireLog,i:int,ch:Input,lane:usize)
    requires 0<=i<rows.len(),charged_lane(rows,i,ch,lane),
    ensures origins::on_port(rows,ch,Some(lane))>=1,
    decreases rows.len(),
{
    if i<rows.len()-1 {
        assert(rows.drop_last()[i]==rows[i]);
        counted(rows.drop_last(),i,ch,lane);
    } else {assert(rows.last()==rows[i]);}
}

proof fn counted_twice(rows:origins::WireLog,a:int,b:int,ch:Input,lane:usize)
    requires 0<=a<b<rows.len(),charged_lane(rows,a,ch,lane),charged_lane(rows,b,ch,lane),
    ensures origins::on_port(rows,ch,Some(lane))>=2,
    decreases rows.len(),
{
    let prev=rows.drop_last();
    assert(prev[a]==rows[a]);
    if b<rows.len()-1 {
        assert(prev[b]==rows[b]);
        counted_twice(prev,a,b,ch,lane);
    } else {
        assert(rows.last()==rows[b]);
        counted(prev,a,ch,lane);
    }
}

// Both indices designate earlier public sends of precisely the received wire.
// Their enrollment owners are read from the scheduler's own append-only table.
pub open spec fn distinct_request_origins(reg:registry::Enrollment,rows:origins::WireLog,i:int,
    a:int,b:int,wire:Seq<u8>)->bool {
    let left=rows[a].0; let right=rows[b].0; let ctx=rows[i].0.context;
    &&& 0<=a<b<i
    &&& left.channel==Input::InitiatorSend && right.channel==Input::InitiatorSend
    &&& left.context==ctx && right.context==ctx && ctx<reg.epochs
    &&& left.session!=right.session
    &&& left.session<reg.contexts.len() && right.session<reg.contexts.len()
    &&& reg.contexts[left.session as int]==ctx && reg.contexts[right.session as int]==ctx
    &&& origins::published(rows[a])==Some((left,wire))
    &&& origins::published(rows[b])==Some((right,wire))
}

pub open spec fn classified(reg:registry::Enrollment,rows:origins::WireLog,i:int,out:Option<Origin>)->bool {
    if !(0<=i<rows.len()) {out.is_none()} else {
        let c=rows[i].0;let input=origins::public_input(c,rows[i].1);
        &&& out==origins::at_receive(rows,i)
        &&& c.channel==Input::InitiatorReceive ==> {
            &&& input.is_some() && out.is_some()
            &&& out==Some(Origin::Missing) || (out matches Some(Origin::Unique(j)) &&
                j<i && origins::candidate(origins::published(rows[j as int]),c,input.unwrap()))
        }
        &&& out==Some(Origin::Ambiguous) ==> {
            &&& c.channel==Input::ResponderReceive && c.session==0 && input.is_some()
            &&& exists|a:int,b:int| #[trigger] distinct_request_origins(reg,rows,i,a,b,input.unwrap())
        }
    }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub proof fn legal_receive_origin(&self,index:usize)
        requires self.valid(),index<self.applications().len(),
        ensures classified(self.enrollment(),self.applications(),index as int,
            origins::at_receive(self.applications(),index as int)),
    {
        self.recorded_addresses();
        let rows=self.applications();let i=index as int;let c=rows[i].0;
        self.origin_slots(c.context);
        assert(c.channel==rows[i].1.channel_spec());
        if let Some(wire)=origins::public_input(c,rows[i].1) {
            let prefix=origins::public_sends(rows).take(i);
            origins::unique_prior(prefix,c,wire);
            match origins::scan(prefix,c,wire) {
                Origin::Missing=>{},
                Origin::Unique(j)=>{assert(prefix[j as int]==origins::published(rows[j as int]));},
                Origin::Ambiguous=>{
                    let (a,b)=choose|a:int,b:int| 0<=a<b<i &&
                        origins::candidate(prefix[a],c,wire) && origins::candidate(prefix[b],c,wire);
                    assert(prefix[a]==origins::published(rows[a]) && prefix[b]==origins::published(rows[b]));
                    let x=rows[a].0;let y=rows[b].0;
                    if c.channel==Input::InitiatorReceive {
                        counted_twice(rows,a,b,Input::ResponderSend,c.context);
                        assert(origins::on_port(rows,Input::ResponderSend,Some(c.context))<=1);
                    } else {
                        if x.session==y.session {
                            self.origin_slots(x.session);
                            counted_twice(rows,a,b,Input::InitiatorSend,x.session);
                            assert(origins::on_port(rows,Input::InitiatorSend,Some(x.session))<=1);
                        }
                        assert(registry::owns_call(self.enrollment(),registry::lane(x),x));
                        assert(registry::owns_call(self.enrollment(),registry::lane(y),y));
                        assert(distinct_request_origins(self.enrollment(),rows,i,a,b,wire));
                    }
                }
            }
        }
    }

    // Read the stored pre-backend verdict through the original public accessor.
    pub fn classified_origin(&self,index:usize)->(out:Option<Origin>)
        requires self.valid(),
        ensures classified(self.enrollment(),self.applications(),index as int,out),
    {
        let out=self.observed_origin(index);
        proof {if index<self.applications().len() {self.legal_receive_origin(index);}}
        out
    }
}
}
