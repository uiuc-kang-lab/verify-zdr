"""Replace the native live dispatcher's per-slot moves with the checked concrete storage."""
from pathlib import Path
import shutil

import check_socket_origin as origin
import stage_live_mailbox as previous

HERE=Path(__file__).resolve().parent
STORE=HERE/"live_row_store.rs"
IDENTITY=HERE/"live_row_identity.rs.in"
APPS=origin.stage.APPS
INPUTS=(Path(__file__),STORE,IDENTITY,previous.ADAPTER)
once=origin.joined.once

def attach(entries):
    effects=entries["confined_boundary"][0].with_name("effects.rs")
    anchor="pub open spec fn assigned_packet<"
    effects.write_text(once(effects.read_text(),anchor,IDENTITY.read_text()+"\n"+anchor))
    for app in APPS:
        root=entries[app][0]
        previous.add_module(root,'include!("protected_enrollment.rs.in");',"mod live_row_store;",STORE)


def between(text,start,end,replacement):
    if text.count(start)!=1 or text.split(start,1)[1].count(end)!=1:
        raise ValueError("different live row source at "+start)
    a=text.index(start);b=text.index(end,a)
    return text[:a]+replacement+text[b:]


def adapter(code):
    code=between(code,"enum Row<'run,","pub struct Live<'run,","use super::live_row_store::Rows;\n")
    code=once(code,"rows: Vec<Row<'run, S, K, F>>","rows: Rows<'run, S, K, F>")
    code=once(code,"rows: Vec::new(),","rows: Rows::new(),")
    code=once(code,"        assert_eq!(slot, self.rows.len());\n        self.rows.push(Row::Closed);",
              "        let place = self.rows.begin(slot, ctx)?;")
    code=once(code,"        let (seat, writing) = receipt?;",
              "        let Some((seat, writing)) = receipt else { place.abandon(); return None; };")
    code=once(code,"            self.parts.reserve_origin(slot, seat)?;\n            return None;",
              "            place.abandon();\n            self.parts.reserve_origin(slot, seat)?;\n            return None;")
    code=once(code,"        let reserved = self.parts.reserve_origin(slot, seat)?;",
              "        let Some(reserved) = self.parts.reserve_origin(slot, seat) else { place.abandon(); return None; };")
    code=once(code,"        self.rows[slot] = Row::Offered(ctx, reserved, opened);",
              "        if !place.opened(reserved, opened) { return None; }")
    old="""        let Some(row) = self.rows.get_mut(slot) else {
            return false;
        };
        if !matches!(row, Row::Offered(..)) {
            return false;
        }
        let Row::Offered(ctx, seat, offered) = std::mem::replace(row, Row::Closed) else {
            unreachable!()
        };"""
    code=once(code,old,"        let Some((ctx, offered, place)) = self.rows.offer(slot) else { return false; };")
    code=once(code,"            self.rows[slot] = Row::Prepared(ctx, seat, second);\n            true","            place.prepared(second)")
    code=once(code,"place.prepared(second)\n        } else {\n            false","place.prepared(second)\n        } else {\n            place.abandon(); false")
    old=old.replace("Offered","Prepared").replace("ctx, seat, offered","ctx, seat, pending")
    code=once(code,old,"        let Some((ctx, pending, place)) = self.rows.second(slot) else { return false; };")
    code=once(code,"        let Some(done) = pending.write(&mut io) else {\n            return false;",
              "        let Some(done) = pending.write(&mut io) else {\n            place.abandon(); return false;")
    code=once(code,"""        let Some(bound) = self.parts.certify_origin(seat, done) else {
            return false;
        };
        self.rows[slot] = Row::Bound(ctx, deferred, bound);
        true""","        place.bind(&self.parts, done, deferred)")
    a="        let Some(Row::Bound(ctx, pending, _)) = self.rows.get_mut(slot) else {"
    b="    pub fn claim(&mut self, slot: usize)"
    code=between(code,a,b,"""        let Some(ctx) = self.rows.awaiting(slot) else { return false; };
        assert!(self.parts.scheduler().second_return(ctx, true));
        self.rows.acknowledge(slot, ctx)
    }
""")
    a="        let row = self.rows.get_mut(slot)?;"
    b="impl<\n        'run,\n        S: measured_server::Primitives<Handshake = nk::Handshake<K>>,"
    return between(code,a,b,"""        self.rows.claim(slot, &mut self.parts).map(|inner| Socket { inner })
    }
}
""")


def attach_native(entries):
    for app in APPS:
        path=entries[app][0].with_name(previous.ADAPTER.name)
        path.write_text(adapter(path.read_text()))

METHODS = ("Place::abandon","Place::opened","Place::prepared","Place::bind","Rows::new","Rows::begin",
           "Rows::offer","Rows::second","Rows::awaiting","Rows::acknowledge","Rows::claim")
DELTAS = {"confined_boundary":2, **dict.fromkeys(APPS,len(METHODS))}
CONTROLS = (
    ("reopen_stale_slot",APPS[0],STORE.name,"live_row_store","Rows::begin",
     "if slot!=self.rows.len(){return None;}","if slot>self.rows.len(){return None;}"),
    ("store_other_offer",APPS[0],STORE.name,"live_row_store","Place::opened",
     " || !r.seat.matches_opened(&o)",""),
    ("store_other_worker",APPS[1],STORE.name,"live_row_store","Place::prepared",
     " || !r.seat.matches_pending(&p)",""),
    ("take_first_prepared_row",APPS[0],STORE.name,"live_row_store","Rows::second",
     "let row=&mut self.rows[slot];let mut old=Row::Closed;core::mem::swap(row,&mut old);\n        let Row::Prepared(",
     "let row=&mut self.rows[0];let mut old=Row::Closed;core::mem::swap(row,&mut old);\n        let Row::Prepared("),
    ("reverse_pending_flush",APPS[1],STORE.name,"live_row_store","Place::bind",
     "*self.row=Row::Bound(self.ctx,pending,b);true","*self.row=Row::Bound(self.ctx,!pending,b);true"),
    ("accept_duplicate_flush_return",APPS[1],STORE.name,"live_row_store","Rows::awaiting",
     "Row::Bound(ctx,true,_)=>Some(*ctx)","Row::Bound(ctx,_,_)=>Some(*ctx)"),
    ("drop_deferred_row",APPS[0],STORE.name,"live_row_store","Rows::claim",
     "self.rows.set(slot,Row::Bound(ctx,flag,same));","let _=(ctx,flag,same);"),
)

EXPECTED = "Both protected row stores preserved live reservations across future slots and repeated operations"


def fixture(source):
    anchor = "                        // No wire operation has started. A different context may run meanwhile."
    if source.count(anchor) != len(APPS):
        raise ValueError("different reverse-completion exercise in the two live application fixtures")
    source = source.replace(anchor, """                        let mut future_host = Wire::default();
                        assert!(!source.prepare_peer(usize::MAX, first));
                        assert!(!source.publish(usize::MAX, &mut future_host, true));
                        assert!(source.claim(usize::MAX).is_none());
                        assert!(!source.return_flush(usize::MAX));
                        assert!(future_host.0.is_empty() && future_host.1 == 0);
""" + anchor)
    marker = f'    println!("{previous.EXPECTED}");'
    return once(source, marker, marker + f'\n    println!("{EXPECTED}");')
