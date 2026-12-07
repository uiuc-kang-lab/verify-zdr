"""Thread an erased admission witness along the selected ordinary scheduler call paths."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = "proof/packet-schedule-resources/evidence.json"
PIN = "f2974010dea5d7cc624f474fe8049308ac7521707b442c38eae26e086bc5a468"


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def pinned(path,expected):
    if sha(path) != expected:
        raise ValueError(f"changed input {path}")


def one(source,old,new):
    if source.count(old) != 1:
        raise ValueError(f"expected one source anchor: {old!r}")
    return source.replace(old,new)


def adjust(path,old,new):
    path.write_text(one(path.read_text(),old,new))


def append(path,text):
    with path.open("a") as stream:
        stream.write("\n"+text)


def method(path,name):
    text=path.read_text()
    matches=list(re.finditer(r"^    (?:pub )?fn "+name+r"(?=[<(])",text,re.M))
    if len(matches)>1:
        matches=[m for m in matches if "pub fn" in m[0]]
    if len(matches)!=1:
        raise ValueError(f"ambiguous method {path}:{name}")
    start=matches[0].start()
    body=text.index("\n    {",start)+5
    end=text.index("\n    }",body)+6
    return text[start:body],text[body:end]


def post(path,name,clause):
    head,body=method(path,name)
    adjust(path,head+body,one(head,"ensures ","ensures "+clause+",\n            ")+body)


def authorized(path,name,delegate,args,var,port,edges=(),return_clause=None,extra=None):
    head,body=method(path,name)
    prev=f"old({var})"
    spec=f"crate::pending::admits(grant, {prev}.ledger(), {prev}.finished(), {port})"
    at=head.index(") ->")
    before=head[:at].rstrip()
    sep=" " if before.endswith(",") else ", "
    with_arg=before+sep+"Ghost(grant): Ghost<Option<crate::pending::Permit>>"+head[at:]
    with_arg=one(with_arg,"fn "+name,"fn "+name+"_entered")
    with_arg=one(with_arg,"requires ","requires "+spec+",\n            ")
    if return_clause:
        head=one(head,"ensures ","ensures "+return_clause.replace("GRANT","None")+",\n            ")
        with_arg=one(with_arg,"ensures ","ensures "+return_clause.replace("GRANT","grant")+",\n            ")
    origin=f"final({var}).finished()!=old({var}).finished() ==> final({var}).finished().last().source==crate::pending::source(grant)"
    with_arg=one(with_arg,"ensures ","ensures "+origin+",\n            ")
    inner=body
    for old,new in edges:
        inner=one(inner,old,new)
    if extra:
        inner=extra(inner)
    wrapper=head+"{ "+delegate+"_entered"+args+" }"
    # Replace using the original source method boundaries after strengthening both forms.
    original_head,original_body=method(path,name)
    adjust(path,original_head+original_body,wrapper+"\n\n"+with_arg+inner)


def observe(path,owner,mod):
    ret="self."+owner+".finished()" if owner else "self.finished@"
    adjust(path,"    pub closed spec fn ledger(&self)",f"    pub closed spec fn finished(&self) -> Seq<crate::pending::Return> {{ {ret} }}\n    pub closed spec fn ledger(&self)")


def keep(var="self"):
    return f"final({var}).finished()==old({var}).finished()"


def growth(var):
    return f"crate::pending::extends(old({var}).finished(),final({var}).finished())"


def returned(var):
    return f"final({var}).finished() == if old({var}).ledger() == final({var}).ledger() {{old({var}).finished()}} else {{old({var}).finished().push(final({var}).finished().last())}}"


def issue_body(site):
    make_cut="""let ghost cut = crate::pending::Open {
            issued:self.ledger(), done:self.finished(),current:call, permit:grant,
            epochs:self.epoch_limit(),attempts:self.attempt_limit(),
        };
        proof {
            assert forall|ch:Input| #[trigger] query_driver::calls(cut.issued,ch)
                <= query_driver::cap(ch,cut.epochs,cut.attempts) by {
                assert(self.meter.count(ch) == query_driver::calls(self.ledger(),ch));
                self.driver.channel_cap(ch);
            }
            crate::pending::enter(cut);
        }
        """
    prefix="crate::pending::Class::"
    if site=="first":
        old="let Some(flight) = self.game.first(call) else { return FirstResult::Silent(call) };"
        invoke="let answer = invoke_first(&mut self.game,call,Ghost(cut));"
        ret=prefix+"First(answer.is_some())"
        suffix="let Some(flight) = answer else { return FirstResult::Silent(call) };"
    elif site=="responder":
        old="let reply = self.game.respond(call, peer);"
        invoke="let reply = invoke_responder(&mut self.game,call,peer,Ghost(cut));"
        ret=prefix+"Responder(reply.is_some())"
        suffix=""
    else:
        old="let output = self.game.apply(call, input);"
        invoke="let output = invoke_application(&mut self.game,call,input,Ghost(cut));"
        ret=prefix+"Application(!(output is Silent))"
        suffix=""
    record=f"""proof {{
            let completed=crate::pending::Return {{call,class:{ret},source:crate::pending::source(grant)}};
            crate::pending::completed(cut,completed);
            self.finished = Ghost(self.finished().push(completed));
        }}"""
    return lambda body:one(body,old,make_cut+invoke+"\n        "+record+"\n        "+suffix)


def stage(work,root=ROOT):
    pinned(root/PARENT,PIN)
    parent=json.loads((root/PARENT).read_bytes())
    for name,pin in parent["inputs_sha256"].items():
        pinned(root/name,pin)
    sys.path.insert(0,str(root/"proof/packet-schedule-resources"))
    from stage import stage as scheduler_stage
    entry=scheduler_stage(work,root)
    for name,pin in parent["staged_sha256"].items():
        pinned(entry.with_name(name),pin)
    folder=entry.parent
    history,stream,pool,sessions,lane=(folder/(name+".rs") for name in
        ("flight_history","flight_stream","first_read_pool","flight_sessions","application_lane"))

    shutil.copy(HERE/"pending.rs",folder/"pending.rs")
    append(entry,"pub mod pending;")
    append(history,(HERE/"invoke.rs").read_text())
    adjust(history,"    meter: Meter,","    meter: Meter,\n    finished: Ghost<Seq<crate::pending::Return>>,")
    adjust(history,"Self { meter: Meter::empty(),","Self { finished: Ghost(Seq::empty()), meter: Meter::empty(),")
    adjust(history,"&&& self.meter.exact()","&&& self.meter.exact()\n        &&& crate::pending::calls(self.finished())==self.ledger()")
    adjust(history,"Self { finished: Ghost(Seq::empty()), meter: Meter::empty(),",
           "let meter=Meter::empty();\n        proof { assert(meter.history() =~= Seq::<Call>::empty()); assert(crate::pending::calls(Seq::empty()) =~= Seq::<Call>::empty()); }\n        "
           "Self { finished: Ghost(Seq::empty()), meter,")
    for path,owner in ((history,None),(pool,"history"),(sessions,"readers"),(entry,"sessions")):
        observe(path,owner,None)
    for path,methods in ((history,("control",)),(pool,("control","open","receive")),
                         (sessions,("control","send","open","receive")),(entry,("setup","open_responder","write_first","read_first","first_flush"))):
        for name in methods:
            post(path,name,keep())
    input_type="crate::first::flight_history::query_driver::Input::"
    first="Some("+input_type+"InitiatorFirst)"
    responder="Some("+input_type+"ResponderFlight)"
    app="Some(input.channel_spec())"
    # Original non-governed entry points call the same entered bodies without a quota.
    true_return={
        "first":"""final(self).finished() == match result {
            FirstResult::Refused=>old(self).finished(),
            FirstResult::Silent(c)=>old(self).finished().push(crate::pending::Return{call:c,class:crate::pending::Class::First(false),source:crate::pending::source(GRANT)}),
            FirstResult::Published(c,_)=>old(self).finished().push(crate::pending::Return{call:c,class:crate::pending::Class::First(true),source:crate::pending::source(GRANT)}),
        }""",
        "responder":"""final(self).finished() == match decision {
            None=>old(self).finished(), Some(r)=>old(self).finished().push(crate::pending::Return{
                call:r.call,class:crate::pending::Class::Responder(r.reply.is_some()),source:crate::pending::source(GRANT)}),
        }""",
        "application":"""final(self).finished() == match result {
            None=>old(self).finished(), Some(r)=>old(self).finished().push(crate::pending::Return{
                call:r.call,class:crate::pending::Class::Application(!(r.output is Silent)),source:crate::pending::source(GRANT)}),
        }""",
    }
    for name,args,target in (("first","attempt",first),("responder","context,peer",responder),("application","id,input",app)):
        authorized(history,name,"self."+name,"("+args+",Ghost(None))","self",target,
                   return_clause=true_return[name]+",\n            "+returned("self"),extra=issue_body(name))

    def edge(old,new):
        return ((old,new),)

    for path,name,delegate,args,var,port,edges in (
        (stream,"publish","Self::publish","history,attempt","history",first,edge("history.first(attempt)", "history.first_entered(attempt,Ghost(grant))")),
        (stream,"dispatch","self.dispatch","history","history",responder,edge("history.responder(self.context, peer)", "history.responder_entered(self.context,peer,Ghost(grant))")),
        (pool,"publish","self.publish","attempt","self",first,edge("FirstWrite::publish(&mut self.history, attempt)","FirstWrite::publish_entered(&mut self.history,attempt,Ghost(grant))")),
        (pool,"dispatch","self.dispatch","context","self",responder,edge("reader.dispatch(&mut self.history)","reader.dispatch_entered(&mut self.history,Ghost(grant))")),
        (pool,"application","self.application","id,input","self",app,edge("self.history.application(id, input)","self.history.application_entered(id,input,Ghost(grant))")),
        (sessions,"publish","self.publish","attempt","self",first,edge("self.readers.publish(attempt)","self.readers.publish_entered(attempt,Ghost(grant))")),
        (sessions,"dispatch","self.dispatch","context","self",responder,edge("self.readers.dispatch(context)","self.readers.dispatch_entered(context,Ghost(grant))")),
        (sessions,"application","self.application","id,input","self",app,edge("self.readers.application(id, input)","self.readers.application_entered(id,input,Ghost(grant))")),
        (entry,"initiate","self.initiate","id","self",first,edge("self.sessions.publish(id)","self.sessions.publish_entered(id,Ghost(grant))")),
        (entry,"respond","self.respond","id","self",responder,edge("self.sessions.dispatch(id)","self.sessions.dispatch_entered(id,Ghost(grant))")),
    ):
        authorized(path,name,delegate,"("+args+",Ghost(None))",var,port,edges,returned(var))

    # The original reader and writer actually select one port from their prior phase.
    receive="crate::eligible(&crate::Event::Dispatch,crate::Position::Application(old(self).stage()))"
    send="crate::eligible(&crate::Event::SendLength(0),crate::Position::Application(old(self).stage()))"
    for name,port,args in (
        ("received",receive,"::<G,P,H>(sessions,Ghost(None))"),
        ("seal",send,"::<G,P>(sessions,plaintext,use_original,Ghost(None))"),
    ):
        authorized(lane,name,"self."+name,args,"sessions",port,
                   edge("sessions.application(self.id, input)","sessions.application_entered(self.id,input,Ghost(grant))"),returned("sessions"))

    advance_edges=(
        ("lane.received::<G,P,H>(sessions)","lane.received_entered::<G,P,H>(sessions,Ghost(grant))"),
        ("lane.seal(sessions, plain, flag)","lane.seal_entered(sessions,plain,flag,Ghost(grant))"),
        ("lane.seal(sessions, public_record::from_length(role,n), false)","lane.seal_entered(sessions,public_record::from_length(role,n),false,Ghost(grant))"),
    )
    authorized(entry,"advance","Self::advance","(book,sessions,id,event,Ghost(None))","sessions",
               "eligible(&event,old(book).view(id))",advance_edges,returned("sessions"))
    step_edges=tuple((f"Self::advance(&mut self.{book},&mut self.sessions,id,event)",
                      f"Self::advance_entered(&mut self.{book},&mut self.sessions,id,event,Ghost(grant))")
                     for book in ("clients","services"))
    authorized(entry,"step","self.step","(side,id,event,Ghost(None))","self","eligible(&event,old(self).position(side,id))",step_edges,returned("self"))
    op_edges=(("self.initiate(id)","self.initiate_entered(id,Ghost(grant))"),
              ("self.respond(id)","self.respond_entered(id,Ghost(grant))"),
              ("self.step(side,id,event)","self.step_entered(side,id,event,Ghost(grant))"))
    authorized(entry,"perform_observed","self.perform_observed","(op,Ghost(None))","self",
               "old(self).potential(&op)",op_edges,returned("self"))
    adjust(entry,"let result = self.scheduler.perform_observed(op);","""let ghost grant = Some(crate::pending::Permit {
            before:self.log(),done:self.scheduler.finished(),selected:self.scheduler.potential(&op),
            limits:self.quotas(),horizon:self.horizon(),
        });
        let result = self.scheduler.perform_observed_entered(op,Ghost(grant));""")
    post(entry,"tick","crate::pending::extends(old(self).machine().finished(),final(self).machine().finished())")
    post(entry,"tick","""final(self).machine().finished()!=old(self).machine().finished() ==>
        final(self).machine().finished().last().source==Some(crate::pending::Source {
            before:old(self).log(), selected:old(self).machine().potential(&op),
            limits:old(self).quotas(), horizon:old(self).horizon(),
        })""")
    append(entry,(HERE/"population.rs").read_text())
    return entry
