// Appended after the unmodified public-allocation-header fixture's run function.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Address { slot: usize, generation: u64 }
impl Address {fn key(self)->(usize,usize){(self.slot,self.generation.try_into().unwrap())}}
use deadlines::watch::{Attempt,Counter as VoteCounter};

enum HistoryItem {
    Data(Address, Vec<u8>),
    Interrupted(Address),
    Mark(Address),
    Stop(Address),
}

fn reading(history: &[HistoryItem], target: Address) -> (Vec<u8>, Option<usize>) {
    let mut word = Vec::new();
    let mut end = None;
    for item in history {
        match item {
            HistoryItem::Data(a, bytes) if *a == target => word.extend(bytes),
            HistoryItem::Mark(a) if *a == target => {
                if end.is_none(){end = Some(word.len());}
            }
            HistoryItem::Stop(a) if *a == target => break,
            HistoryItem::Interrupted(a) if *a == target => {},
            _ => {},
        }
    }
    (word, end)
}


fn streaming(history:&[HistoryItem],target:Address,bits:u16,k:usize)->(Attempt,usize) {
    let mut attempt=Attempt::new(target.key(),bits,k).unwrap();
    for item in history {
        match item{
            HistoryItem::Data(a,b)=>attempt.push(a.key(),b),
            HistoryItem::Mark(a)=>attempt.mark(a.key()),
            HistoryItem::Stop(a) if *a==target=>break,
            _=>{},
        }
    }
    let (word,end)=reading(history,target);
    assert_eq!(attempt.vote(),b::stopped_tester::verdict(&word,end,bits,k));
    (attempt,word.len())
}

fn streaming_controls(pair:&PairWords)->usize {
    let addr=Address{slot:OWNER,generation:GENERATION};
    let other=Address{slot:OWNER,generation:GENERATION+1};
    let w=&pair.authentic[1];let bits=pair.challenge[1];let k=pair.k;
    let cases=[
        vec![HistoryItem::Data(addr,w[..88+k-1].to_vec()),HistoryItem::Mark(addr),
             HistoryItem::Data(addr,w[88+k-1..].to_vec()),HistoryItem::Mark(addr)],
        vec![HistoryItem::Data(addr,w.to_vec()),HistoryItem::Mark(other)],
        vec![HistoryItem::Data(addr,w[..88+k].to_vec()),HistoryItem::Mark(addr),
             HistoryItem::Data(addr,w[88+k..].to_vec()),HistoryItem::Data(addr,vec![0;8577])],
    ];
    for h in &cases{assert!(!streaming(h,addr,bits,k).0.vote());}
    cases.len()
}

// The participant receives only the event rows actually delivered on this slot.
// A successful captured layout authorizes the original public writer.
fn returned_prefix(address: Address, size: u32, k: usize, stop:bool) -> Vec<u8> {
    let mut book: Vec<_> = (0..=address.slot).map(|_| Capture::new(address.generation)).collect();
    let mut permit = None;
    let rows = path(size);
    for r in rows {
        permit = capture::deliver(&mut book, address.slot, address.generation, r);
    }
    let bus = Rc::new(RefCell::new(Bus::default()));
    let pipe = Pipe { bus: bus.clone(), server: false };
    let (io, watch, trace) = transport(pipe,vec![Step::Interrupted, Step::Progress(k)]);
    let public = Public::open(permit.expect("timely allocation release"),io,watch);
    let (again, first, _) = public.advance();
    assert_eq!(first,Step::Interrupted);
    assert!(bus.borrow().input.is_empty());
    let public = match again {Advance::Again(next) => next, _ => panic!("lost interrupted owner")};
    if stop {
        public.stop();
        assert!(bus.borrow().input.is_empty());
        assert_eq!(trace.borrow().len(),3);
        return Vec::new();
    }
    let (next, returned, _) = public.advance();
    assert_eq!(returned,Step::Progress(k));
    match next {
        Advance::Again(p) if k < 4 => {p.stop();}
        Advance::Done(p) if k == 4 => {p.stop();}
        _ => panic!("wrong retained cursor"),
    }
    assert_eq!(trace.borrow()[0],Moment::Issue(address.slot,4));
    assert_eq!(trace.borrow()[3],Moment::Issue(address.slot,4));
    let bytes=bus.borrow().input.clone();
    assert_eq!(bytes,&size.to_be_bytes()[..k]);
    bytes
}

struct PairWords { k:usize, challenge:[u16;2], authentic:[Vec<u8>;2] }

fn honest_pair(k:usize,right:u16) -> PairWords {
    let challenge=[0,right];
    let authentic = challenge.map(|bits| run(bits,k,0,Test::Deliver));
    let cut=88+k;
    for choice in 0..2 {
        let w=&authentic[choice];
        assert!(b::stopped_tester::verdict(w,Some(cut),challenge[choice],k));
        assert!(!b::stopped_tester::verdict(w,Some(cut-1),challenge[choice],k));
    }
    // Same public handshake prefix and preceding header bytes; this cut distinguishes the pair.
    assert_eq!(&authentic[0][..cut-1],&authentic[1][..cut-1]);
    assert_ne!(authentic[0][cut-1],authentic[1][cut-1]);
    assert!(run(right,k,0,Test::StopBefore).is_empty());
    PairWords{k,challenge,authentic}
}

#[derive(Clone,Copy,PartialEq,Eq)]
enum Policy { Honest, Shared, Revealing, Stopping }

// The fixed shared decision may depend on previous publicly returned total lengths
// and the round, all of which are determined before the current choice.
fn prediction(previous:&[usize])->usize {
    previous.iter().fold(previous.len(),|state,&bytes| state.rotate_left(1)^bytes) % 2
}
fn releases_differ(level:usize,node:usize)->bool {
    (level==1 && node==0) || (level==2 && node==0)
}
fn casts(pair:&PairWords, choice:usize, layout:u32, addr:Address, stop:bool)->(Attempt,usize) {
    let k=pair.k;
    let actual=&pair.authentic[choice];
    let sibling=Address {slot:addr.slot+1,generation:addr.generation};
    let stale=Address {slot:addr.slot,generation:addr.generation+1};
    let publication=returned_prefix(addr,layout,k,stop);
    let mut history=vec![
        HistoryItem::Data(addr,actual[..88].to_vec()),
        HistoryItem::Interrupted(addr),
        HistoryItem::Data(sibling,pair.authentic[1-choice][88..88+k].to_vec()),
        HistoryItem::Mark(stale),
    ];
    if stop { history.push(HistoryItem::Stop(addr)); } else {
    history.extend([
        HistoryItem::Data(addr,publication),
        HistoryItem::Mark(addr),
        HistoryItem::Stop(sibling),
        HistoryItem::Data(stale,vec![0xfa;7]),
        // The later suffix is supplied for the matching private choice. This
        // illustrative ideal word need not authenticate as a Snow transcript.
        HistoryItem::Data(addr,actual[88+k..].to_vec()),
    ]);
    }
    let (word,end)=reading(&history,addr);
    if stop{
        assert_eq!(word.len(),88);
        assert!(end.is_none());
    }else{
        assert_eq!(end,Some(88+k)); assert_eq!(word.len(),actual.len());
    }
    streaming(&history,addr,pair.challenge[choice],k)
}

#[derive(Debug, Default)]
struct Counts { win:usize, escape:usize, escaped_wins:usize, stopped:usize, nested:usize }
fn enumerate(q:usize,m:usize,which:Policy,pairs:&[PairWords;2])->Counts {
    let mut result=Counts::default();
    for code in 0..(1usize<<q) {
        let mut score=0;
        let mut counter=VoteCounter::new(q as u32,m as u32);
        let mut node=0;
        let mut prior=Vec::new();
        let mut escaped=false;
        for level in 0..q {
            let expected=if score==m {Some(true)}else if score+q-level<m {Some(false)}else{None};
            assert_eq!(counter.verdict(),expected);
            if counter.verdict().is_some(){break;}
            let choice=(code>>(q-level-1))&1;
            let pair=&pairs[level%2];
            let stop=which==Policy::Stopping && level==1 && node==0;
            let leak=which==Policy::Revealing && releases_differ(level,node);
            let old=prediction(&prior);
            let layout=|bit:usize|256+u32::from(pair.challenge[if leak{bit}else{old}]);
            let addr=Address{slot:level+2,generation:101+level as u64};
            let (attempt,len) = if which==Policy::Honest {
                let word=&pair.authentic[choice];
                let real=Address{slot:OWNER,generation:GENERATION};
                let end=88+pair.k;
                let a=streaming(&[HistoryItem::Data(real,word[..88].to_vec()),HistoryItem::Interrupted(real),
                               HistoryItem::Data(real,word[88..end].to_vec()),HistoryItem::Mark(real),
                               HistoryItem::Data(real,word[end..].to_vec())],real,pair.challenge[choice],pair.k);
                assert!(a.0.vote());a
            }else{
                let lv=casts(pair,0,layout(0),addr,stop);
                let rv=casts(pair,1,layout(1),addr,stop);
                if stop {assert!(!lv.0.vote() && !rv.0.vote());}
                else if leak {
                    assert!(path(layout(0))[1].event != path(layout(1))[1].event);
                    assert!(lv.0.vote() && rv.0.vote());
                    if escaped {result.nested+=1;}
                    escaped=true;
                }else{
                    assert_eq!(layout(0),layout(1));
                    assert_ne!(lv.0.vote(),rv.0.vote());
                }
                if choice==0 {lv}else{rv}
            };
            if stop {result.stopped+=1;break;}
            score+=usize::from(attempt.vote());
            counter.record(attempt);
            prior.push(len);
            node=2*node+choice;
        }
        assert_eq!(counter.verdict()==Some(true),score==m);
        result.win+=usize::from(score==m);
        result.escape+=usize::from(escaped);
        result.escaped_wins+=usize::from(escaped && score==m);
    }
    result
}

fn main(){
    let pairs=[honest_pair(3,256),honest_pair(4,1)];
    let checked:usize=pairs.iter().map(streaming_controls).sum();
    assert_eq!(checked,6);
    for (q,m,tail) in [(3,3,1usize),(4,3,5usize)] {
        for (name,policy) in [("honest",Policy::Honest),("shared",Policy::Shared),
                              ("revealing",Policy::Revealing),("stopping",Policy::Stopping)]{
            let c=enumerate(q,m,policy,&pairs);
            match policy {
                Policy::Honest => assert_eq!(c.win,1usize<<q),
                Policy::Shared => {assert_eq!(c.win,tail);assert_eq!(c.escape,0);}
                Policy::Revealing => {
                    assert_eq!(c.escape,1usize<<(q-1));assert!(c.nested>0);
                    assert!(c.win<=tail+c.escaped_wins && c.escaped_wins<=c.escape);
                }
                Policy::Stopping => {assert_eq!(c.stopped,1usize<<(q-1));assert!(c.win<=tail);}
            };
            println!("tree {q} {m} {name} {} {} {} {} {}",c.win,c.escape,c.escaped_wins,c.stopped,c.nested);
        }
    }
    for pair in &pairs{
        for (bits,w) in pair.challenge.iter().zip(&pair.authentic){
            print!("honest {} {} {} ",pair.k,bits,w.len());
            for b in digest(w){print!("{b:02x}");}
            println!();
        }
    }
}
