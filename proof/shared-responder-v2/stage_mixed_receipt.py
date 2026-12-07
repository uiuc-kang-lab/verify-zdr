"""Expose the pending receipt lengths and carry returned writer facts through the two dispatchers."""
from pathlib import Path

HERE=Path(__file__).resolve().parent
FILES=tuple(HERE / name for name in ('legacy_receipt_lane.rs.in','legacy_receipt_scheduler.rs.in','v2_receipt.rs.in','v2_receipt_window.rs.in','mixed_receipt.rs'))
INPUTS=(Path(__file__),*FILES)

def once(s,key,value):
    if s.count(key)!=1: raise ValueError('different receipt source at '+key)
    return s.replace(key,value)

def legacy(root):
    lane=root.with_name('application_lane.rs')
    anchor='    pub fn remaining_write('
    l=once(lane.read_text(),anchor,FILES[0].read_text()+anchor)
    anchor='pub fn write(&mut self, event: Transfer<usize>) -> (bytes: Vec<u8>)'
    start=l.index(anchor);pos=l.index('        ensures ',start)
    l=l[:pos]+"""        ensures crate::receipt_effect(crate::Position::Application(old(self).stage()),old(self).prefix(),old(self).writer_wire(),
                crate::Event::Write(event),crate::Outcome::Bytes(bytes),crate::Position::Application(final(self).stage()),final(self).prefix()),
            """+l[pos+16:]
    anchor='        proof { w.bounds(); }\n        let part = w.advance(event);'
    l=once(l,anchor,'        let ghost pre=*w; let ghost event_in=event;\n'+anchor)
    anchor='        bytes.extend_from_slice(part);\n        proof { w.bounds(); }'
    l=once(l,anchor,anchor+"""
        proof {
            let offer=pre.wire().subrange(pre.cursor() as int,pre.limit());
            assert(offer.len()==pre.limit()-pre.cursor());
            assert(bytes@ =~= offer.take(bytes.len() as int));
            let n=match event_in{Transfer::Progress(k) if k<=offer.len()=>k as int,_=>0};
            assert(bytes.len()==n);
            assert(w.prefix()==pre.prefix()+bytes@);
            assert(pre.prefix().len()==pre.cursor());
            assert(pre.limit()==if pre.prefix().len()<4{4int}else{pre.wire().len() as int});
            assert(crate::receipt_window(crate::Position::Application(Stage::Writing(Phase::Receipt)),pre.prefix(),pre.wire())==Some((false,offer)));


        }""")
    lane.write_text(l)
    s=root.read_text()
    anchor='    fn advance(book:'
    start=s.index(anchor); pos=s.index('        ensures ', start)
    s=s[:pos]+'''        ensures receipt_effect(old(book).view(id),old(book).prefix(id),old(book).wire(id),event,out,final(book).view(id),final(book).prefix(id)),
            '''+s[pos+16:]
    start=s.index('    pub fn observed_step(');pos=s.index('        ensures ',start)
    s=s[:pos]+'''        ensures receipt_effect(old(self).position(side,id),old(self).prefix(side,id),old(self).writer_wire(side,id),event,out,final(self).position(side,id),final(self).prefix(side,id)),
            '''+s[pos+16:]
    anchor='    pub fn observed_wire(&mut self,side:Side,event:Event,report:&mut Option<ReceiptWork>)->(o:Outcome)'
    start=s.index(anchor);pos=s.index('        ensures ',start)
    s=s[:pos]+'''        ensures side==Side::Client ==> receipt_effect(old(self).position(side),old(self).prefix(side),old(self).receipt_wire(),event,o,final(self).position(side),final(self).prefix(side)),
            '''+s[pos+16:]
    anchor='(SharedOp::Wire(side,event),SharedOutcome::Wire(out,report))=>{'
    s=once(s,anchor,anchor+'''
            &&& side==Side::Client ==> receipt_effect(prior.position(side),prior.prefix(side),prior.receipt_wire(),event,out,next.position(side),next.prefix(side))''')
    root.write_text(s+'\n'+FILES[1].read_text())

def application(root):
    record=root.with_name('owned_records.rs')
    anchor='    pub fn progress(&mut self,n:usize)'
    record.write_text(once(record.read_text(),anchor,FILES[3].read_text()+anchor))
    steps=root.with_name('application_steps.rs.in');s=steps.read_text()
    a=s.index('    pub fn progress(');b=s.index('            bytes.len()>0 ==> ',a)
    s=s[:b]+'''            output==Output::Receipt && old(self).receipt_writer(socket).is_some() ==> {
                let w=old(self).receipt_writer(socket).unwrap();let t=final(self).receipt_writer(socket);
                &&& t matches Some(v) && v.wire()==w.wire() && v.part()==w.part() && v.cursor()==w.cursor()+bytes.len()
                &&& bytes.len()==if n<=w.limit()-w.cursor(){n}else{0}
                &&& bytes@==w.wire().subrange(w.cursor() as int,w.cursor()+bytes.len())
            },
'''+s[b:]
    a=s.index('    pub fn returned(');b=s.index('            (socket<old(self).seats().len()',a)
    s=s[:b]+'''            output==Output::Receipt && old(self).receipt_writer(socket).is_some() ==> {
                let w=old(self).receipt_writer(socket).unwrap();let t=final(self).receipt_writer(socket);
                &&& t matches Some(v) && v.wire()==w.wire() && v.cursor()==w.cursor()
                    && v.part()==if !applied{w.part()}else if !ok{Part::Failed}else{match w.part(){Part::Header=>Part::Body,Part::Body=>Part::Flush,_=>Part::Done}}
                &&& applied==(!matches!(w.part(),Part::Done|Part::Failed) && (!ok || w.cursor()==w.limit()))
            },
'''+s[b:]
    steps.write_text(s+'\n'+FILES[2].read_text())
