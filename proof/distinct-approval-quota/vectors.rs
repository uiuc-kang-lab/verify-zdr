// Only the verifier's public decision postprocessing and the restricted issuer
// budget are exercised here. Backend documents are invalid one-byte markers.
use confined_boundary::{gate::Limited,issuer::{Claim,Issuer,IssueEvent},observer::Observer};
use std::{cell::Cell,collections::BTreeSet,rc::Rc};
use vstd::prelude::Seq;

struct Marker { calls:Rc<Cell<usize>> }
impl Issuer for Marker {
    type Permit=Claim;
    fn activity(&self)->Seq<IssueEvent>{unreachable!()}
    fn authorized(_:Claim)->bool{unreachable!()}
    fn statement(c:&Claim)->Claim{*c}
    fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!()}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn hash(_:&[u8])->[u8;32]{[0;32]}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{(c.key[0]!=0).then_some(*c)}
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{
        self.calls.set(self.calls.get()+1);
        (c.key[0]!=1).then_some(vec![0xff])
    }
}

fn selected_gate(target:Option<usize>,budget:usize) {
    let calls=Rc::new(Cell::new(0));
    let mut limited=Limited::new(Marker{calls:Rc::clone(&calls)},target,budget);
    let mut left=budget;
    let mut expected=0usize;
    for (slot,key) in [(0,0),(0,1),(1,2),(0,2),(1,2),(1,1),(0,2)] {
        let claim=Claim{context:slot,challenge:[7;32],key:[key;32],deployment:[[0;32];4],
            request:1,response:1,binding:[0;32]};
        let permit=limited.authorize(&claim);
        if key==0 {assert!(permit.is_none());continue;}
        let charged=target.is_none()||target==Some(slot);
        let forwarded=!charged||left>0;
        if forwarded {
            expected+=1;
            if charged {left-=1;}
        }
        let reply=limited.issue(permit.expect("authorized"));
        assert_eq!(reply,(forwarded && key!=1).then_some(vec![0xff]));
        assert_eq!(calls.get(),expected);
        assert_eq!(limited.audit(),budget);
    }
}

fn main() {
    let mut prefixes=0;
    for mut path in 0..8usize.pow(4) {
        let mut observer=Observer::new();
        let mut reference=BTreeSet::new();
        for _ in 0..4 {
            let choice=(path%8) as u8;
            path/=8;
            let mut nonce=[0;32];
            // Collide in 31 octets, differ only in the final octet.
            nonce[31]=choice/2;
            let passed=choice%2!=0;
            if passed {reference.insert(nonce);}
            observer.record(&nonce,passed);
            for k in 0..=4 {assert_eq!(observer.over(k),reference.len()>k);}
            prefixes+=1;
        }
    }
    let mut gates=0;
    for slot in [None,Some(0),Some(1)] {
        for budget in 0..=3 {selected_gate(slot,budget);gates+=1;}
    }
    println!("{prefixes} observed prefixes; {gates} issuer schedules");
}
