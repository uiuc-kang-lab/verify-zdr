// Appended to the unchanged public Script and Witness of the selected size-guard fixture.
fn probe(name:&str,case:Case,weight:usize,bit:bool,cap:[u64;7]) {
    let (mut d,mut q)=start(1,1);
    let mut p=Witness::new(bit);
    let mut raw=Script::new(case);
    println!("run {bit} {name} {weight}");
    while let Some((cmd,b))=raw.sample() {
        let (act,answer)=dispatch(&mut d,&mut q,&mut p,cmd,b,0);
        let phase=if raw.index<8 {"setup"} else {"suffix"};
        if let Action::Forward(c)=act {
            let (_,length,_,_)=entries(&p).last().copied().unwrap();
            println!("tick {phase} {} {} {} {length}",c.channel.port_name(),c.context,c.session);
        } else {
            println!("tick {phase} none");
        }
        raw.offered(cmd,act,answer);
    }
    let (mut d,mut q)=start(1,1);
    let mut p=Witness::new(bit);
    let mut script=Script::new(case);
    let mut g=driver_guard::meter::Guard::new(cap);
    while let Some((cmd,b))=script.sample() {
        let Some((act,answer))=driver_guard::limited::step(&mut g,&mut d,&mut q,&mut p,cmd,b,0) else { break };
        script.offered(cmd,act,answer);
    }
    assert_eq!(script.rows,raw.rows[..script.index]);
    assert_eq!(q.calls.len(),p.seen.len());
    for j in 0..7 {
        assert_eq!(g.used[j] as usize,p.seen.iter().filter(|e|driver_guard::limited::index(e.0.channel) as usize==j).count());
        assert!(g.used[j]<=cap[j]);
    }
    if g.stopped {
        let before=q.calls.len();let (cmd,b)=script.sample().unwrap();
        assert!(driver_guard::limited::step(&mut g,&mut d,&mut q,&mut p,cmd,b,0).is_none());
        assert_eq!(q.calls.len(),before);assert_eq!(p.seen.len(),before);
    }
    println!("end {} {}",g.stopped,p.seen.len());
}
fn main(){
    for bit in [false,true] {
        for (n,c,w) in [("min",Case::Min,3),("two",Case::Two,2),("adaptive",Case::Adaptive,5),("early",Case::Early,1)] {
            probe(n,c,w,bit,[1;7]);
        }
        let mut cap=[1;7];cap[0]=0;
        probe("counter",Case::Min,1,bit,cap);
    }
}
