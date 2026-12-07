"""Record the original Snow fixture's public increments and returning private records."""
from pathlib import Path
import json
from stage import load

def capture(root,work,deps,verus,lib):
    parent=root/"proof/interleaved-issued-application"
    rt=load("r19_ordinary_bank",parent/"runtime.py")
    src=(parent/"vectors.rs").read_text()
    src=rt.change(src,"fn send(bank:",'''thread_local!{static JOURNAL:RefCell<Option<Rc<RefCell<Tap>>>>=RefCell::new(None);}
fn hexed(bytes:&[u8])->String {bytes.iter().map(|b| format!("{b:02x}")).collect::<String>()}
fn send(bank:''')
    src=rt.change(src,"    endpoint::recorded_turn::<_,_,_,_,_,TestHash>(bank,Action{address:(slot,generation),phase})",
'''    let kind=match &phase {Phase::Checkpoint(k)=>format!("c{k}"),Phase::Finish(stop)=>format!("f{}",*stop as u8)};
    let tap=JOURNAL.with(|j|j.borrow().as_ref().unwrap().clone());
    let before=tap.borrow().ops.len();
    let result=endpoint::recorded_turn::<_,_,_,_,_,TestHash>(bank,Action{address:(slot,generation),phase});
    let tape=tap.borrow();
    let bytes=|direction:bool|tape.ops[before..].iter().filter(|x| x.1==direction && x.2).flat_map(|x|x.3.iter().copied()).collect::<Vec<u8>>();
    if tape.ops[before..].iter().any(|x|x.0!=if slot==0{19}else{23}){panic!("wrong pipe");}
    let verdict=match &result {R::Quiet=>"quiet",R::Checkpoint(_)=>"cut",R::Failed=>"failure",
      R::End(Outcome::Complete(_),_)=>"complete", R::End(Outcome::Stopped,_)=>"stop",R::End(_,_)=>"failure"};
    println!("step|{slot}|{generation}|{kind}|{verdict}|{}|{}",hexed(&bytes(true)),hexed(&bytes(false)));
    result''')
    src=rt.change(src,"    let (a,abus,acalls)=prepare",'''    JOURNAL.with(|j|*j.borrow_mut()=Some(tap.clone()));
    println!("case|{}|{}",first_closes as u8,fail_flush as u8);
    let (a,abus,acalls)=prepare''')
    src=src.replace("=>s.private.into_private_record()",'=>{let record=s.private.into_private_record();println!("private|{}",hexed(&record));record}')
    here=work/"fixture-source";here.mkdir();(here/"vectors.rs").write_text(src)
    original=rt.run;captured=[]
    def watch(cmd,cwd):
        out=original(cmd,cwd)
        if len(cmd)==1:
            lines=out.strip().splitlines();captured.append(lines[:-1]);return lines[-1]
        return out
    rt.run=watch
    original_meta=rt.fixture(root,here,work/"snow",deps,verus,lib,load)
    if len(captured)!=2 or captured[0]!=captured[1]:raise ValueError("nonreproducible complete ordinary bank captures")
    variants={}
    for line in captured[0]:
        pieces=line.split("|")
        if pieces[0]=="case":
            name={"10":"stop","00":"full","01":"failed"}["".join(pieces[1:])]
            steps=variants[name]=[]
        elif pieces[0]=="step":
            _,s,g,cmd,kind,left,right=pieces
            address=[int(s),int(g)]
            act={"address":address,"op":"checkpoint","size":int(cmd[1:])} if cmd[0]=="c" else {"address":address,"op":"finish","stop":cmd=="f1"}
            steps.append({"action":act,"kind":kind,"client":left,"server":right,"private":[]})
        elif pieces[0]=="private":
            if steps[-1]["kind"]!="complete" or steps[-1]["private"]:raise ValueError("unattributed private return")
            steps[-1]["private"].append({"address":steps[-1]["action"]["address"],"kind":"record","bytes":pieces[1]})
        else:raise ValueError("unexpected capture line")
    return variants, original_meta
