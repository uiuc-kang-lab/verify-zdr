"""Elaborate the pinned methods with inspection counters and append observations."""
import json
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
PARENT="proof/ready-delivery-scheduler/evidence.json"
PIN="5e1e15596451cbbeeae5e49be98e84cb1a7427630e006b303cf2f37b22fd262a"

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def pinned(p,h):
    if digest(p)!=h:
        raise ValueError(f"changed input {p}")

def once(s,old,new):
    if s.count(old)!=1:
        raise ValueError(f"ambiguous original source {old}")
    return s.replace(old,new)

def method(text,owner,fn):
    impl=text.index("impl<'a,R> "+owner+"<'a,R> {")
    m=re.search(r"^    (?:pub )?fn "+re.escape(fn)+r"\(",text[impl:],re.M)
    at=impl+m.start()
    return text[at:text.index("\n    }",at)+6]

def augment(source,name,parameters,post,pre=None):
    source=once(source,"fn "+name+"(","fn cost_"+name+"(")
    args=source.index(")")
    source=source[:args]+","+parameters+source[args:]
    if pre is not None:
        source=once(source,"        ensures ",("        requires "+pre+",\n        ensures ")
                    if "        requires " not in source else "        ensures ")
        if "requires "+pre+"," not in source:
            source=once(source,"        requires ","        requires "+pre+",")
    return once(source,"        ensures ","        ensures "+post+",\n            ")

def clauses(trace,row,success):
    cond=(f"if {success} " if success else "")
    def value(n,size):
        alt=" else {old("+n+")@}" if success else ""
        return f"final({n})@=={cond}{{old({n})@.add({size})}}"+alt
    parts=[value("marks",trace+".len()")]
    if row:
        parts+=[value("rows",row)]
    return ", ".join(parts)

MARKS="marks:&mut Ghost<Growth>"
ROWS="rows:&mut Ghost<Growth>"
COUNT="inspected:&mut usize"

def erase_observations(s):
    body=s[s.index("\n    {\n"):]
    body=re.sub(r"(?m)^ *\*inspected\+=1;\n","",body)
    body=body.replace(",*inspected==i,",",")
    body=body.replace("observed_push(&mut self.rows,row,rows);","self.rows.push(row);")
    body=re.sub(r"observed_push\(&mut self.events,(Mark::[^;]+),marks\);",r"self.events.push(\1);",body)
    for before,after in (
        ("self.cost_busy(who,inspected)","self.busy(who)"),
        ("self.board.cost_release(op,inspected,rows,marks)","self.board.release(op)"),
        ("self.cost_choose_public(inspected)","self.choose_public()"),
        ("self.board.cost_choose(i,marks)","self.board.choose(i)"),
        ("self.board.cost_deliver(i,marks)","self.board.deliver(i)"),
        ("self.board.cost_store(ready,marks)","self.board.store(ready)"),
    ):
        body=body.replace(before,after)
    return body

def same_body(old,metered):
    if erase_observations(metered)!=old[old.index("\n    {\n"):]:
        raise ValueError("metered executable or proof body differs after removing observations")

def instrument(source):
    get=lambda owner,fn:method(source,owner,fn)
    busy=augment(get("Board","busy"),"busy",COUNT,
        "self.admission_scan(who,yes,*final(inspected))","*old(inspected)==0")
    busy=once(busy,"invariant i<=self.rows.len(),","invariant i<=self.rows.len(),*inspected==i,")
    busy=once(busy,"            if same(self.rows[i].owner,who)","            *inspected+=1;\n            if same(self.rows[i].owner,who)")
    release=augment(get("Board","release"),"release",",".join([COUNT,ROWS,MARKS]),
        "old(self).admission_scan(owner(op),old(self).clash(owner(op)),*final(inspected)), "
        "id.is_some() ==> *final(inspected)==old(self).count(), "+
        clauses("old(self).trace()","old(self).count()","id.is_some()"),"*old(inspected)==0")
    release=once(release,"self.busy(who)","self.cost_busy(who,inspected)")
    release=once(release,"self.rows.push(row);","observed_push(&mut self.rows,row,rows);")
    def mark_push(s):
        return re.sub(r"self\.events\.push\((Mark::[^;]+)\);",r"observed_push(&mut self.events,\1,marks);",s,count=1)
    release=mark_push(release)
    simple=[]
    for fn,ok in (("choose","job.is_some()"),("store",None),("deliver","out.is_some()")):
        s=augment(get("Board",fn),fn,MARKS,clauses("old(self).trace()",None,ok))
        simple.append(mark_push(s))

    selector=augment(get("ReadyBoard","choose_public"),"choose_public",COUNT,
        "*final(inspected)==if self.h().shape() is Pair {2int} else {0int}","*old(inspected)==0")
    for i in ("                let first=self.board.rows[a].owner;","                let second=self.board.rows[b].owner;"):
        selector=once(selector,i,"                *inspected+=1;\n"+i)
    new=once(get("ReadyBoard","new"),"pub fn new()","pub fn cost_new()")
    new=once(new,"ensures out.valid(),","ensures out.valid(),out.board().trace().len()==0,")
    rel=augment(get("ReadyBoard","release"),"release",",".join([COUNT,ROWS,MARKS]),
        "old(self).board().admission_scan(owner(op),old(self).board().clash(owner(op)),*final(inspected)), "
        "id.is_some() ==> *final(inspected)==old(self).h().released, "+
        clauses("old(self).board().trace()","old(self).board().count()","id.is_some()"),"*old(inspected)==0")
    rel=once(rel,"self.board.release(op)","self.board.cost_release(op,inspected,rows,marks)")
    adv=augment(get("ReadyBoard","advance"),"advance",COUNT+","+MARKS,
        "*final(inspected)==if old(self).h().shape() is Pair {2int} else {0int}, "+
        clauses("old(self).board().trace()",None,"!(out is Wait)"),"*old(inspected)==0")
    adv=once(adv,"self.choose_public()","self.cost_choose_public(inspected)")
    for fn in ("choose","deliver"):
        adv=once(adv,f"self.board.{fn}(i)",f"self.board.cost_{fn}(i,marks)")
    fin=augment(get("ReadyBoard","finish"),"finish",MARKS,clauses("old(self).board().trace()",None,None))
    fin=once(fin,"self.board.store(ready);","self.board.cost_store(ready,marks);")

    # The costed paths must retain exactly the original data and worker operations.
    # Count source role sites before expanding the overlay rather than accepting new calls.
    if busy.count("while ")!=1 or busy.count("self.rows[i].owner")!=1:
        raise ValueError("unexpected owner scan path")
    if selector.count("self.board.rows[")!=2 or selector.count("inspected+=1")!=2:
        raise ValueError("unexpected incremental owner lookup path")
    for s in (release,*simple):
        if s.count("observed_push(&mut self.events,")!=1 or "self.events.push(" in s:
            raise ValueError("unmetered management mark append")
    for owner,names,bodies in (("Board",["busy","release","choose","store","deliver"],[busy,release,*simple]),
                               ("ReadyBoard",["new","choose_public","release","advance","finish"],[new,selector,rel,adv,fin])):
        for fn,body in zip(names,bodies,strict=True):
            same_body(get(owner,fn),body)
    return ("verus! {\nimpl<'a,R> Board<'a,R> {\n"+"\n".join([busy,release,*simple])
            +"\n}\nimpl<'a,R> ReadyBoard<'a,R> {\n"+"\n".join([new,selector,rel,adv,fin])+"\n}\n}\n")

def stage(root,work):
    pinned(root/PARENT,PIN)
    parent=json.loads((root/PARENT).read_bytes())
    for n,h in parent["inputs_sha256"].items():pinned(root/n,h)
    sys.path.insert(0,str((root/PARENT).parent))
    from ready_stage import stage as original
    entry=original(root,work)
    pinned(entry,parent["staged_entry_sha256"])
    original_source=entry.read_text()
    with entry.open("a") as out:
        out.write("\n"+(HERE/"growth.rs").read_text()+"\n"+instrument(original_source)+"\n"+(HERE/"ledger.rs").read_text())
    return entry
