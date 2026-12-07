"""Keep the observed ordinary producer invocation at each side of the external record proof."""
from pathlib import Path
from stage_certified_socket import joined

HERE=Path(__file__).resolve().parent
ARTICLE=HERE/"opaque_selected_records.rs.in"
INPUTS=(Path(__file__),ARTICLE)
once=joined.once
READOUT="""            &&& out.request_plain() matches Some(clear) ==> ({
                let t=out.after().calls().last();let h=w.producer();
                &&& t.0==clear.skip(9) && t.1.len()==w.limits().1
                &&& h.measured(t.0,t.1,t.2,out.after().callback_decisions())
            })
"""

def attach(entries):
    root=entries["confined_boundary"][0]
    p=root.with_name("composition.rs");src=p.read_text()
    start=src.index("pub fn serve<T: Transport, H: Handler>")
    end=src.index("/// Construct and encrypt the exact authorized client request",start)
    a="        old(gate).terminal() ==> final(handler).calls() == old(handler).calls()"
    extra="""        final(handler).calls()!=old(handler).calls() ==> ({
            let t=final(handler).calls().last();
            &&& t.1.len()==maximum_response && old(handler).measured(t.0,t.1,t.2,final(handler).callback_decisions())
        }),
"""
    p.write_text(src[:start]+once(src[start:end],a,extra+a)+src[end:])
    p=root.with_name("effects.rs");src=p.read_text()
    a="            &&& out.write_calls().len()>=2 ==> out.sent().len()>=4"
    if src.count(a)!=3:raise ValueError("changed addressed record worker contracts")
    p.write_text(src.replace(a,READOUT+a))
    p=entries["issued_outputs"][0].with_name("opaque_record_service.rs")
    a="            r.source()==self.actor(),"
    extra="""            r.request_plain() matches Some(clear) ==> ({
                let t=r.after().calls().last();
                &&& t.0==clear.skip(9) && t.1.len()==self.actor().limits().1
                &&& self.actor().producer().measured(t.0,t.1,t.2,r.after().callback_decisions())
            }),
"""
    p.write_text(once(p.read_text(),a,extra+a))
    p=p.with_name("opaque_service_comparison.rs")
    a="    ensures comparison(middle(o.0),measured(o.1)),"
    extra="""
        middle(o.0).plain matches Some(q) ==> ({
            let t=middle(o.0).after.last();let h=local.actor().producer();
            &&& t.0==q.skip(9) && t.1.len()==local.actor().limits().1
            &&& h.allowed(t.0,t.1,t.2) && h.measured(t.0,t.1,t.2,o.0.after().callback_decisions())
        }),
        measured(o.1).plain matches Some(q) ==> ({
            let t=measured(o.1).after.last();let h=cert.worker().producer();
            &&& t.0==q.skip(9) && t.1.len()==cert.worker().limits().1
            &&& h.allowed(t.0,t.1,t.2) && h.measured(t.0,t.1,t.2,o.1.after().callback_decisions())
        }),"""
    p.write_text(once(once(p.read_text(),a,a+extra),"proof fn write_result(a:Trace","pub proof fn write_result(a:Trace"))
    p=entries["owned_application"][0].with_name("selected_producer.rs")
    with p.open("a") as f:f.write("\n"+ARTICLE.read_text())

MODULE="selected_producer"
CONTROLS=(
    ("associate_a_different_qualified_offer","owned_application","selected_producer.rs",MODULE,"eligible",
     "profile.epoch().offer()==service.original().encoded(),profile.model().approval()==MODEL_SHA256@,\n        owned::source_record",
     "profile.model().approval()==MODEL_SHA256@,\n        owned::source_record"),
    ("ignore_each_producers_returned_poll_rule","owned_application","selected_producer.rs",MODULE,"external_records",
     "#[trigger] model::follows_policy(rule,p) && model::follows_policy(rule,q))\n            ==>","#[trigger] model::follows_policy(rule,p))\n            ==>"),
    ("remove_digest_collision_alternative","owned_application","selected_producer.rs",MODULE,"external_records",
     "==> ((h.bytes()!=j.bytes() && C::digest(h.bytes())==C::digest(j.bytes()))",
     "==> ((false)"),
    ("reuse_the_previous_poll_receipt","confined_boundary","composition.rs","composition","serve",
     "t.1.len()==maximum_response && old(handler).measured(t.0,t.1,t.2,final(handler).callback_decisions())",
     "t.1.len()==maximum_response && old(handler).measured(t.0,t.1,t.2,old(handler).callback_decisions())"),
)
