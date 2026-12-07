// Staged with the original stopped-reader Local, Notice, change and recover definitions.
#[derive(PartialEq, Eq)]
enum Guess { Byte(u8), Eof, Wait }
#[derive(PartialEq, Eq)]
pub enum ResultAtCut { Byte(u8), Eof, WouldBlock }

fn predict(fin_seen:bool, queued:usize, public_byte:u8)->(guess:Guess)
    ensures guess==if queued>0 {Guess::Byte(public_byte)} else if fin_seen {Guess::Eof} else {Guess::Wait},
        public_byte==0 ==> fallback(fin_seen,queued as nat)==match guess {
            Guess::Byte(b)=>ResultAtCut::Byte(b), Guess::Eof=>ResultAtCut::Eof, Guess::Wait=>ResultAtCut::WouldBlock,
        },
{
    if queued>0 {Guess::Byte(public_byte)} else if fin_seen {Guess::Eof} else {Guess::Wait}
}

pub open spec fn extending(a:Local,b:Local)->bool {
    &&& a.sent.is_prefix_of(b.sent)
    &&& a.used==b.used && a.pending==b.pending && a.end==b.end
    &&& a.shut ==> b.shut && a.sent==b.sent
}

// Other sockets can consume, stop or issue reads during the samples. On
// this socket the receiver is exclusive; new arrivals and FIN remain possible.
proof fn interval(r:Route, s:Local, events:Seq<Notice>, states:Seq<Local>)
    requires states.len()==events.len()+1, states[0]==s,
        forall|i:int| 0<=i<events.len() ==> {
            let n=#[trigger] events[i]; let l=states[i];
            &&& states[i+1]==change(l,r,n)
            &&& route(n)==r ==> enabled(l,n) && (n is Commit || n is Shut)
        },
    ensures extending(s,states.last()),
    decreases events.len(),
{
    if events.len()>0 {
        let j=events.len() as int-1;
        interval(r,s,events.drop_last(),states.drop_last());
        let n=events[j]; let l=states[j];
        assert(states[j+1]==change(l,r,n));
        assert(extending(s,l));
        match n {Notice::Commit(k,b) if k==r=>{
            assert(l.sent.is_prefix_of(l.sent+b));
        }, _=>{}}
        assert(extending(l,states.last()));
        assert(s.sent.is_prefix_of(states.last().sent));
    } else {
        assert(states.last()==s);
        assert(s.sent.is_prefix_of(s.sent));
    }
}

pub open spec fn result(l:Local)->ResultAtCut {
    if l.used<l.sent.len() {ResultAtCut::Byte(l.sent[l.used as int])}
    else if l.shut {ResultAtCut::Eof} else {ResultAtCut::WouldBlock}
}

proof fn sample_order(r:Route, flag:Local, count:Local, read:Local, public_byte:u8)
    requires extending(flag,count), extending(count,read), count.used<=count.sent.len(),
        read.pending==1, !read.end,
        count.used<count.sent.len() ==> count.sent[count.used as int]==public_byte,
    ensures
        count.used<count.sent.len() ==> result(read)==ResultAtCut::Byte(public_byte)
            && recover(read,Notice::Read(r,1))==Some(Event::Read(r,seq![public_byte])),
        flag.shut && count.used==count.sent.len() ==> result(read)==ResultAtCut::Eof
            && recover(read,Notice::Eof(r))==Some(Event::Eof(r)),
{
    if count.used<count.sent.len() {
        assert(read.sent[read.used as int]==public_byte);
        assert(read.sent.subrange(read.used as int,read.used as int+1) =~= seq![public_byte]);
    }
}

proof fn ambiguity(byte:u8)->(w:(Local,Local,Local))
    ensures ({
        let (l,e,d)=w;
        &&& l.pending==1 && !l.end && !l.shut && l.used==l.sent.len()
        &&& extending(l,l) && extending(l,e) && extending(l,d)
        &&& result(l)==ResultAtCut::WouldBlock && result(e)==ResultAtCut::Eof && result(d)==ResultAtCut::Byte(byte)
    }),
{
    let l=Local{pending:1,..empty()};
    let eof=Local{shut:true,..l};
    let data=Local{sent:seq![byte],..l};
    assert(l.sent.is_prefix_of(data.sent));
    (l,eof,data)
}

// A zero count taken *before* a positive FIN indication can coexist with a
// byte buffered before FIN. Reversing the prescribed sampling order is unsound.
proof fn reversed(byte:u8)->(w:(Local,Local,Local))
    ensures ({
        let (count,arrived,flag)=w;
        &&& count.used==count.sent.len() && extending(count,arrived) && extending(arrived,flag)
        &&& flag.shut && result(flag)==ResultAtCut::Byte(byte)
    }),
{
    let (l,_,d)=ambiguity(byte);
    let f=Local{shut:true,..d};
    assert(d.sent.is_prefix_of(f.sent));
    (l,d,f)
}

// If delivery, close and consumption are all excluded during this interval,
// the open-empty report is also conclusive for a nonblocking read at its end.
proof fn quiet(r:Route,s:Local,events:Seq<Notice>,states:Seq<Local>)
    requires states.len()==events.len()+1, states[0]==s,
        forall|i:int| 0<=i<events.len() ==> route(#[trigger] events[i])!=r
            && states[i+1]==change(states[i],r,events[i]),
    ensures states.last()==s,
    decreases events.len(),
{
    if events.len()>0 {
        let j=events.len() as int-1;
        quiet(r,s,events.drop_last(),states.drop_last());
        assert(states[j+1]==change(states[j],r,events[j]));
        assert(states[j]==s);
        match events[j] { _=>{} }
    }
}

proof fn quiet_read(r:Route,s:Local,events:Seq<Notice>,states:Seq<Local>)
    requires s.used==s.sent.len(), !s.shut, !s.end, s.pending==1,
        states.len()==events.len()+1, states[0]==s,
        forall|i:int| 0<=i<events.len() ==> route(#[trigger] events[i])!=r
            && states[i+1]==change(states[i],r,events[i]),
    ensures result(states.last())==ResultAtCut::WouldBlock,
{
    quiet(r,s,events,states);
}

// Each row is an addressed first-byte probe. The fallback for an unresolved
// nonblocking poll is WouldBlock. Other execution effects may require separate charges.
pub struct Probe { pub route:Route, pub flag:Local, pub count:Local, pub read:Local }
pub open spec fn admitted_probe(p:Probe)->bool {
    extending(p.flag,p.count) && extending(p.count,p.read) && p.count.used<=p.count.sent.len()
        && p.read.pending==1 && !p.read.end
        && (p.count.used<p.count.sent.len() ==> p.count.sent[p.count.used as int]==0u8)
}
pub open spec fn fallback(fin:bool,queued:nat)->ResultAtCut {
    if queued>0 {ResultAtCut::Byte(0)} else if fin {ResultAtCut::Eof} else {ResultAtCut::WouldBlock}
}
pub open spec fn predicted(p:Probe)->ResultAtCut {fallback(p.flag.shut,(p.count.sent.len()-p.count.used) as nat)}
pub open spec fn raced(p:Probe)->bool {
    !p.flag.shut && p.count.used==p.count.sent.len() && (p.read.shut || p.read.used<p.read.sent.len())
}
proof fn first_byte(p:Probe)
    requires admitted_probe(p),
    ensures (predicted(p)!=result(p.read))==raced(p),
{
    sample_order(p.route,p.flag,p.count,p.read,0u8);
}
spec fn charged(ps:Seq<Probe>)->bool decreases ps.len() {
    ps.len()>0 && (raced(ps.last()) || charged(ps.drop_last()))
}
proof fn stopped(ps:Seq<Probe>)
    requires forall|i:int| 0<=i<ps.len() ==> admitted_probe(#[trigger] ps[i]),
    ensures (ps.map(|_,p:Probe|predicted(p))!=ps.map(|_,p:Probe|result(p.read)))==charged(ps),
    decreases ps.len(),
{
    if ps.len()>0 {
        let a=ps.map(|_,p:Probe|predicted(p)); let b=ps.map(|_,p:Probe|result(p.read));
        let prev=ps.drop_last();
        stopped(prev);
        first_byte(ps.last());
        assert(a.drop_last() =~= prev.map(|_,p:Probe|predicted(p)));
        assert(b.drop_last() =~= prev.map(|_,p:Probe|result(p.read)));
        assert(a.last()==predicted(ps.last()) && b.last()==result(ps.last().read));
        assert(a.drop_last().push(a.last()) =~= a);
        assert(b.drop_last().push(b.last()) =~= b);
    } else {
        assert(ps.map(|_,p:Probe|predicted(p)) =~= ps.map(|_,p:Probe|result(p.read)));
    }
}
struct Trial { mass:nat, rows:Seq<Probe> }
spec fn tally(ts:Seq<Trial>,f:spec_fn(Seq<Probe>)->bool)->nat decreases ts.len() {
    if ts.len()==0 {0} else {tally(ts.drop_last(),f)+if f(ts.last().rows){ts.last().mass}else{0}}
}
proof fn observer_bound(ts:Seq<Trial>,test:spec_fn(Seq<ResultAtCut>)->bool)
    requires forall|i:int,j:int| 0<=i<ts.len() && 0<=j<ts[i].rows.len() ==> admitted_probe(#[trigger] ts[i].rows[j]),
    ensures ({
        let a=tally(ts,|ps:Seq<Probe>|test(ps.map(|_,p:Probe|predicted(p))));
        let b=tally(ts,|ps:Seq<Probe>|test(ps.map(|_,p:Probe|result(p.read))));
        let cost=tally(ts,|ps:Seq<Probe>|charged(ps));
        a<=b+cost && b<=a+cost
    }),
    decreases ts.len(),
{
    if ts.len()>0 {
        let row=ts.last(); let ps=row.rows;
        assert forall|j:int| 0<=j<ps.len() implies admitted_probe(#[trigger] ps[j]) by {
            assert(ts[ts.len()-1].rows[j]==ps[j]);
        }
        stopped(ps);
        observer_bound(ts.drop_last(),test);
    }
}
