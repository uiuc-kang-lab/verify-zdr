"""Retain the original registered finish's scheduler-wide application log as erased evidence."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = ('stage_scheduled_receipt.py', 'scheduled_game_receipt.rs.in')


def route(root):
    code = root.read_text()

    def change(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError('different registered receipt at ' + old)
        code = code.replace(old, new)

    field = '    receive_key: Ghost<Seq<u8>>,'
    change(field, field + '\n    application_rows: Ghost<OriginalApplications>,')
    change('use application_scheduler::flight_sessions::Out as OriginalReply;', '''use application_scheduler::flight_sessions::Out as OriginalReply;
use application_scheduler::flight_sessions::first_read_pool::flight_stream::flight_history as old_history;
pub type OriginalApplications = old_history::ApplicationLog;''')
    source = '                &&& out.key()==b.receiver().receive_key()'
    change(source, '''                &&& out.original_rows()==a.applications() && a.applications()==final(ledger).base().view().machine().applications()
                &&& out.original_rows().drop_last()==b.applications() && b.applications()==old(ledger).base().view().machine().applications()
''' + source)
    anchor = '        GameReceipt{check,receive_key:key}'
    change(anchor, '''        let rows=Ghost(ledger.base().view().machine().applications());
        proof {
            if check is Installed {
                let previous=old(ledger).base().view().machine().applications();
                assert(rows@.drop_last() =~= previous);
            }
        }
        GameReceipt{check,receive_key:key,application_rows:rows}''')
    insert = '    pub closed spec fn result(&self)->ReceiptCheck'
    change(insert, '    pub closed spec fn original_rows(&self)->OriginalApplications { self.application_rows@ }\n' + insert)
    anchor = '        &&& self.result().certified::<C>()'
    change(anchor, anchor + '''
        &&& self.result() matches ReceiptCheck::Installed{ciphertext,returned,installation,..} ==> ({
            let xs=self.original_rows();let g=installation@.grant();let row=xs.last();
            &&& xs.len()>0 && old_history::no_receive(xs.drop_last(),g.address().0)
            &&& row.0.channel==old_history::query_driver::Input::InitiatorReceive
            &&& (row.0.session,row.0.context)==g.address()
            &&& row.1 matches application_scheduler::flight_sessions::In::ReceiveResponse(v) && v@==ciphertext@
            &&& row.2==OriginalReply::Receipt(returned)
        })''')
    anchor = '                &&& finished(*old(app),label,id) && g.address()==id.address()'
    change(anchor, anchor + """
                &&& row.published(true).is_some()==(cmd.wire_v2 && callable_receipt(old(app).receipt_window(label)))
                &&& row.published(false).is_some()==(cmd.wire_old && callable_receipt(mixed_receipt::original_window(*old(ledger),g.seat())))
                &&& (row.published(true).is_some()!=row.published(false).is_some()) ==> row.published(true)!=row.published(false)
""")
    anchor = '        Some(cuts.step(app,label,v2_host,&mut self.owner,ledger,self.wire,old_host,cmd))'
    change(anchor, """        let left=Ghost(app.receipt_window(label));
        let right=Ghost(mixed_receipt::original_window(*ledger,self.wire));
        let lh=Ghost(*v2_host);let rh=Ghost(*old_host);
        let value=cuts.step(app,label,v2_host,&mut self.owner,ledger,self.wire,old_host,cmd);
        proof {
            let row=cuts.rows().last();
            assert(row.certified());
            if cmd.wire_v2 { available_return(lh@,*v2_host,label,left@,value.v2); }
            if cmd.wire_old { available_return(rh@,*old_host,label,right@,value.old); }
        }
        Some(value)""")
    root.write_text(code + '\n' + (HERE/'scheduled_game_receipt.rs.in').read_text() + '\n')
