// This file is appended to the qualified public predictor's scheduler crate.
use crate::packet_events as cv;
use crate::packet_export as public_packet;

verus! {

// The projection keeps the public scheduler log unchanged. Game-only event
// values and their attribution to activations live only in this ghost ledger.
pub struct PacketTrace {
    pub events: Seq<cv::Event>,
    pub rows: Seq<usize>,
    pub public_context: spec_fn(usize)->(Seq<u8>,Seq<u8>),
    pub digest: spec_fn(Seq<u8>)->[u8;32],
    pub original_arm: bool,
}
impl PacketTrace {
    pub open spec fn framed(&self)->spec_fn(Seq<u8>)->Seq<u8> {
        |wire:Seq<u8>| public_packet::frame((self.digest)(wire)@)
    }
    pub open spec fn selected(&self, input:In)->Option<Seq<u8>> {
        match input {
            In::Request(v,original)=>Some(if original || self.original_arm {v@}
                else {public_packet::dummy(public_packet::Role::Request,v.len() as nat)}),
            In::Response(v,original)=>Some(if original || self.original_arm {v@}
                else {public_packet::dummy(public_packet::Role::Response,v.len() as nat)}),
            _=>None,
        }
    }
    pub open spec fn occurrence(&self,log:origins::WireLog,i:int)->bool {
        let e=self.events[i]; let pos=self.rows[i] as int; let row=log[pos];
        let call=row.0; let input=row.1; let output=row.2;
        &&& 0<=pos<log.len() && e.fields.counter==0
        &&& (self.public_context)(call.context)==(e.fields.static_key,e.fields.prologue)
        &&& match e.site {
            cv::Site::SendI|cv::Site::SendR=>{
                &&& e.receipt.is_none()
                &&& (if e.site==cv::Site::SendI {input is Request && call.channel==Input::InitiatorSend}
                     else {input is Response && call.channel==Input::ResponderSend && call.session==0})
                &&& output matches Out::Ciphertext(v) && v@==e.fields.ciphertext
                &&& self.selected(input)==Some(e.fields.plaintext)
            },
            cv::Site::ReceiveR=> { &&& e.receipt.is_none() && call.channel==Input::ResponderReceive && call.session==0
                &&& input matches In::ReceiveRequest(v) && v@==e.fields.ciphertext
                &&& output is Silent },
            cv::Site::ReceiveI|cv::Site::Receipt=> { &&& call.channel==Input::InitiatorReceive
                &&& input matches In::ReceiveResponse(v) && v@==e.fields.ciphertext
                &&& output matches Out::Receipt(d) &&
                    (if e.site==cv::Site::Receipt {e.receipt==Some(public_packet::frame(d@))} else {e.receipt.is_none()}) },
        }
    }
    pub open spec fn at(&self,i:int,row:int,site:cv::Site)->bool {
        0<=i<self.events.len() && self.rows[i] as int==row && self.events[i].site==site
    }
    pub open spec fn public_coverage(&self,log:origins::WireLog)->bool {
        forall|r:int| 0<=r<log.len() ==> {
            let row=#[trigger] log[r];
            &&& row.2 is Ciphertext && row.0.channel==Input::InitiatorSend ==> exists|i:int| #[trigger] self.at(i,r,cv::Site::SendI)
            &&& row.2 is Ciphertext && row.0.channel==Input::ResponderSend ==> exists|i:int| #[trigger] self.at(i,r,cv::Site::SendR)
            &&& row.2 is Receipt ==> exists|i:int| #[trigger] self.at(i,r,cv::Site::ReceiveI)
                && self.at(i+1,r,cv::Site::Receipt) && self.events[i].fields==self.events[i+1].fields
        }
    }
    pub open spec fn faithful(&self,log:origins::WireLog)->bool {
        &&& self.public_coverage(log)
        &&& self.rows.len()==self.events.len()
        &&& forall|i:int| 0<=i<self.events.len() ==> #[trigger] self.occurrence(log,i)
        &&& forall|i:int,j:int| 0<=i<j<self.events.len() ==> (#[trigger] self.rows[i])<=(#[trigger] self.rows[j])
        // A single send activation executes one send site. A successful client
        // receive and its ensuing receipt are two event sites on one call.
        &&& forall|i:int,j:int| 0<=i<j<self.events.len() && self.rows[i]==self.rows[j]
            ==> ((#[trigger] self.events[i]).site==cv::Site::ReceiveI && (#[trigger] self.events[j]).site==cv::Site::Receipt
                 && self.events[i].fields==self.events[j].fields)
    }
}

pub open spec fn registered_alias(t:PacketTrace,s:Call,r:Call)->bool {
    s.context!=r.context && (t.public_context)(s.context)==(t.public_context)(r.context)
}

pub open spec fn found(t:PacketTrace,log:origins::WireLog,q:cv::Query,i:int,j:int)->bool {
    let src=t.rows[j] as int; let dst=t.rows[i] as int; let a=log[src]; let b=log[dst];
    let f=t.events[i].fields;
    &&& cv::match_at(q,t.events,i,j,t.framed()) && 0<=src<dst<log.len()
    &&& origins::published(a)==Some((a.0,f.ciphertext)) && origins::public_input(b.0,b.1)==Some(f.ciphertext)
    &&& t.selected(a.1)==Some(f.plaintext) && f.counter==0
    &&& q==cv::Query::Receipt ==> (b.2 matches Out::Receipt(d) && d==(t.digest)(f.ciphertext) && public_packet::frame(d@)==t.framed()(f.ciphertext))
    &&& if a.0.context==b.0.context {
        &&& origins::candidate(origins::published(a),b.0,f.ciphertext)
        &&& if q==cv::Query::ResponderReceives {
            origins::at_receive(log,dst)==Some(Origin::Unique(src as usize)) || origins::at_receive(log,dst)==Some(Origin::Ambiguous)
        } else {origins::at_receive(log,dst)==Some(Origin::Unique(src as usize))}
    } else { registered_alias(t,a.0,b.0) }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    proof fn from_earlier(&self,t:PacketTrace,q:cv::Query,i:int,j:int)
        requires self.valid(), t.faithful(self.applications()), cv::match_at(q,t.events,i,j,t.framed()),
        ensures found(t,self.applications(),q,i,j),
    {
        let log=self.applications(); let es=t.events;
        let src=t.rows[j] as int;let dst=t.rows[i] as int;let s=log[src].0;let r=log[dst].0;
        assert(t.occurrence(log,i) && t.occurrence(log,j));
        assert(t.rows[j]<=t.rows[i]);
        assert(src<dst);
        let wire=es[i].fields.ciphertext;
        assert(origins::published(log[src])==Some((s,wire)) && origins::public_input(r,log[dst].1)==Some(wire));
        if q==cv::Query::Receipt {
            let out=log[dst].2->Receipt_0; let expected=(t.digest)(wire);
            assert(public_packet::frame(out@)==public_packet::frame(expected@));
            assert(public_packet::frame(out@).skip(4) =~= out@);
            assert(public_packet::frame(expected@).skip(4) =~= expected@);
            assert(out =~= expected);
        }
        if s.context==r.context {
            assert(origins::candidate(origins::published(log[src]),r,wire));
            let tape=origins::public_sends(log).take(dst); assert(tape[src]==origins::published(log[src]));
            self.legal_receive_origin(dst as usize);
            origins::unique_prior(tape,r,wire);
            match origins::scan(tape,r,wire) {
                Origin::Missing=>{assert(!origins::candidate(tape[src],r,wire));},
                Origin::Unique(k)=>{if k as int!=src {assert(!origins::candidate(tape[src],r,wire));}},
                Origin::Ambiguous=>{},
            }
        }
    }
    pub proof fn public_source(&self,t:PacketTrace,q:cv::Query,i:int)
        requires self.valid(), t.faithful(self.applications()), 0<=i<t.events.len(), cv::antecedent(q,t.events[i]),
            cv::prefix_counts(q,t.events,t.framed()),
        ensures found(t,self.applications(),q,i,cv::numbered(q,t.events)(i)),
    {
        cv::causal(q,t.events,t.framed());
        cv::earlier(q,t.events,i,cv::numbered(q,t.events),t.framed());
        self.from_earlier(t,q,i,cv::numbered(q,t.events)(i));
    }

    // A single cutoff after this complete public activation also suffices.
    // This allows both the receive and receipt sites on one activation and
    // does not require a game adversary to stop between internal events.
    pub proof fn at_completed_row(&self,t:PacketTrace,q:cv::Query,i:int,k:int) -> (j:int)
        requires self.valid(),t.faithful(self.applications()),0<=i<k<=t.events.len(),cv::antecedent(q,t.events[i]),
            t.rows[k-1]==t.rows[i], k==t.events.len() || t.rows[k]!=t.rows[i],
            cv::counts(q,t.events.take(k),t.framed()),
        ensures found(t,self.applications(),q,i,j),
    {
        let sub=t.events.take(k);
        assert(sub[i]==t.events[i]);
        let j=cv::whole(q,sub,i,t.framed()); assert(sub[j]==t.events[j]);
        if i<=j {
            if i<j {assert(t.rows[i]<=t.rows[j]);}
            if j<k-1 {assert(t.rows[j]<=t.rows[k-1]);}
            assert(t.rows[i]==t.rows[j]);
        }
        assert(j<i); self.from_earlier(t,q,i,j); j
    }
    pub proof fn receipt_source(&self,t:PacketTrace,row:usize)
        requires self.valid(), t.faithful(self.applications()),row<self.applications().len(),
            self.applications()[row as int].2 is Receipt, cv::prefix_counts(cv::Query::Receipt,t.events,t.framed()),
        ensures exists|i:int| t.at(i,row as int,cv::Site::Receipt) && #[trigger] found(t,self.applications(),
                cv::Query::Receipt,i,cv::numbered(cv::Query::Receipt,t.events)(i)),
    {
        let log=self.applications(); let r=row as int;
        let k=choose|k:int| #[trigger] t.at(k,r,cv::Site::ReceiveI) && t.at(k+1,r,cv::Site::Receipt)
                         && t.events[k].fields==t.events[k+1].fields;
        self.public_source(t,cv::Query::Receipt,k+1);
    }

    // A single complete-run CV query supplies a source without an order hint.
    // Give the public consumer the exact direction, selected record and which
    // additional condition would make that source an earlier same-context row.
    pub proof fn whole_source(&self,t:PacketTrace,q:cv::Query,i:int) -> (j:int)
        requires self.valid(),t.faithful(self.applications()),0<=i<t.events.len(),cv::antecedent(q,t.events[i]),
            cv::counts(q,t.events,t.framed()),
        ensures ({let src=t.rows[j] as int; let dst=t.rows[i] as int; let log=self.applications();
            let a=log[src]; let b=log[dst]; let f=t.events[i].fields;
            &&& cv::same_at(q,t.events,i,j,t.framed()) && src!=dst
            &&& origins::published(a)==Some((a.0,f.ciphertext)) && origins::public_input(b.0,b.1)==Some(f.ciphertext)
            &&& t.selected(a.1)==Some(f.plaintext) && f.counter==0
            &&& registered_alias(t,a.0,b.0) || (origins::candidate(origins::published(a),b.0,f.ciphertext) && (src<dst || dst<src))
        }),
    {
        let j=cv::whole(q,t.events,i,t.framed()); let log=self.applications();
        assert(t.occurrence(log,i) && t.occurrence(log,j));
        j
    }
    pub fn authenticated_lookup(&self,index:usize,Ghost(t):Ghost<PacketTrace>,Ghost(q):Ghost<cv::Query>,Ghost(i):Ghost<int>)
        ->(result:Option<Origin>)
        requires self.valid(), t.faithful(self.applications()),0<=i<t.events.len(),index==t.rows[i],
            cv::antecedent(q,t.events[i]),cv::prefix_counts(q,t.events,t.framed()),
        ensures result==origins::at_receive(self.applications(),index as int),
            found(t,self.applications(),q,i,cv::numbered(q,t.events)(i)),
    {
        proof {self.public_source(t,q,i);}
        self.classified_origin(index)
    }
}
}
