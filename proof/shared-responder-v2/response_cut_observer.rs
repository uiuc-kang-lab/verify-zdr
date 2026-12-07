//! Returned application bytes and a separately addressed private completion at one cut.
use super::*;
use vstd::prelude::*;

verus! {

pub ghost struct Cut<H: Checkpoint> {
    pub socket: usize,
    pub count: Option<usize>,
    pub writer: Option<Write>,
    pub work: Option<Work<H>>,
    pub bytes: Seq<u8>,
    pub poll: Option<usize>,
    pub reply: Option<PrivateResult<H>>,
}

pub open spec fn writer_at<H: Checkpoint,P:PrivatePort<H>>(seats:Seq<Seat<P,H>>, socket:usize)->Option<Write> {
    if socket < seats.len() { seats[socket as int].writer(Output::Response) } else { None }
}

pub open spec fn active_at<H: Checkpoint,P:PrivatePort<H>>(seats:Seq<Seat<P,H>>, socket:usize)->Option<Work<H>> {
    if socket >= seats.len() { None } else {
        match seats[socket as int].account() { Account::Active(w) => Some(w), _ => None }
    }
}

pub open spec fn transferred(w:Option<Write>, n:Option<usize>)->Seq<u8> {
    match (w,n) {
        (Some(v),Some(k)) if k <= v.limit()-v.cursor() => v.wire().subrange(v.cursor() as int, v.cursor()+k),
        _ => Seq::empty(),
    }
}

impl<H:Checkpoint> Cut<H> {
    pub open spec fn valid<C:client::Primitives>(self)->bool {
        &&& self.writer matches Some(v) ==> v.valid()
        &&& self.bytes==transferred(self.writer,self.count)
        &&& self.work matches Some(w) ==> w.valid::<C>() && w.order().socket()==self.socket && self.writer==w.response_write()
        &&& ((self.work matches Some(w) && w.prepared().is_some()) && self.poll==Some(self.socket)) ==> self.reply.is_none()
        &&& self.reply matches Some(r) ==> r.valid::<C>() && self.poll==Some(r.order().socket())
    }

    pub open spec fn initial_header(self)->bool {
        self.work matches Some(w) && w.response().is_some() &&
            (self.writer matches Some(v) && v.part()==Part::Header && v.cursor()==0)
    }

    pub proof fn header_bytes<C:client::Primitives>(self)
        requires self.valid::<C>(), self.initial_header(),
        ensures self.bytes.len()<=4,
            self.bytes==self.writer.unwrap().wire().take(self.bytes.len() as int),
            self.count matches Some(n) ==> (n<=4 ==> self.bytes.len()==n),
    {
        let w=self.writer.unwrap();
        assert(w.wire().len()>=4);
        match self.count {
            Some(n) if n<=4 => {assert(w.wire().subrange(0,n as int) =~= w.wire().take(n as int));},
            _ => {assert(self.bytes =~= w.wire().take(0));},
        }
    }

    pub open spec fn private(self)->Option<(nat,Seq<u8>)> {
        match self.reply {
            Some(r) => Some((r.order().home(),r.response().produced().bytes())),
            None => None,
        }
    }
}

// Only the public byte vector enters the wire observation. The private completion
// (including its returned Boolean) belongs to the environment's separate interface.
pub fn sample<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>, socket:usize, count:Option<usize>, private_socket:Option<usize>,
)->(out:(Vec<u8>,bool,Ghost<Cut<H>>))
    requires old(app).valid(),
    ensures final(app).valid(), final(app).log()==old(app).log(),
        final(app).seats().len()==old(app).seats().len(), ({
            let c=out.2@;
            &&& c.valid::<C>() && c.socket==socket && c.count==count && c.poll==private_socket
            &&& c.writer==writer_at(old(app).seats(),socket) && c.work==active_at(old(app).seats(),socket)
            &&& c.bytes==out.0@ && c.reply.is_some()==out.1
            &&& c.reply matches Some(r) ==> ({
                let i=r.order().socket() as int;
                let a=old(app).seats()[i].port();
                let b=final(app).seats()[i].port();
                &&& i<old(app).seats().len() && a.address()==r.order().home()
                &&& b.delivered()==a.delivered().push(r.response().produced().bytes())
            })
            &&& private_socket matches Some(s) ==> (s<old(app).seats().len() && c.reply.is_none() ==>
                final(app).seats()[s as int].port()==old(app).seats()[s as int].port())
        }),
{
    let ghost before=app.seats();
    let ghost writer=writer_at(before,socket);
    let ghost work=active_at(before,socket);
    proof {
        if socket < before.len() {
            assert(before[socket as int].valid::<C>(app.log()));
        }
    }
    let bytes=match count { Some(n)=>app.progress(socket,Output::Response,n), None=>Vec::new() };
    let ghost middle=app.seats();
    proof {
        if work matches Some(w) && w.prepared().is_some() {
            assert(old(app).parked(socket).is_some());
            assert(app.parked(socket)==old(app).parked(socket));
            let current=middle[socket as int].account()->Active_0;
            assert(middle[socket as int].valid::<C>(app.log()));
            assert(current.valid::<C>());
            assert(current.prepared().is_some() && current.response().is_none());
            assert(current.receipt_write().is_none());
        }
    }
    if let Some(t)=private_socket {
        proof { if t<before.len() { assert(middle[t as int].port()==before[t as int].port()); } }
    }
    let (delivered,Ghost(reply))=match private_socket {
        Some(other)=>app.complete(other), None=>(false,Ghost(None)),
    };
    let ghost c=Cut{socket,count,writer,work,bytes:bytes@,poll:private_socket,reply};
    if let Some(t)=private_socket {
        proof {
            if t < before.len() {
                assert(middle[t as int].valid::<C>(app.log()));
                assert(middle[t as int].port()==before[t as int].port());
            }
        }
    }
    (bytes,delivered,Ghost(c))
}
// The recorder has no public field or arbitrary append operation. Each element
// is obtained from the actual calls in sample; keeping one recorder per run
// is part of instantiating that run's stopped observation law.
pub struct Journal<H:Checkpoint> { rows:Ghost<Seq<Cut<H>>> }

impl<H:Checkpoint> Journal<H> {
    pub closed spec fn rows(&self)->Seq<Cut<H>> {self.rows@}
    pub open spec fn valid<C:client::Primitives>(&self)->bool {
        forall|i:int| 0<=i<self.rows().len() ==> (#[trigger] self.rows()[i]).valid::<C>()
    }
    pub fn new()->(j:Self) ensures j.rows()==Seq::<Cut<H>>::empty() {
        Self{rows:Ghost(Seq::empty())}
    }
}

pub fn sample_into<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>, journal:&mut Journal<H>,
    socket:usize,count:Option<usize>,private_socket:Option<usize>,
)->(out:(Vec<u8>,bool,Ghost<Cut<H>>))
    requires old(app).valid(),old(journal).valid::<C>(),
    ensures final(app).valid(),final(app).log()==old(app).log(), final(journal).valid::<C>(),
        final(journal).rows()==old(journal).rows().push(out.2@),
        out.2@.valid::<C>() && out.2@.socket==socket && out.2@.count==count && out.2@.poll==private_socket,
        out.2@.work==active_at(old(app).seats(),socket) && out.2@.writer==writer_at(old(app).seats(),socket),
        out.0@==out.2@.bytes && out.1==out.2@.reply.is_some(),
{
    let out=sample(app,socket,count,private_socket);
    proof {
        let prior=journal.rows();
        journal.rows=Ghost(prior.push(out.2@));
        assert forall|i:int| 0<=i<journal.rows().len() implies
            (#[trigger] journal.rows()[i]).valid::<C>() by {
            if i<prior.len() {assert(journal.rows()[i]==prior[i]);}
            else {assert(journal.rows()[i]==out.2@);}
        }
    }
    out
}

}
