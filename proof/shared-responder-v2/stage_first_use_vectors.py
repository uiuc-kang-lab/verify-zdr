"""Exercise both first-use writers against the real registered V2 session callbacks."""
from pathlib import Path
import check_peer_delivery as parent

HERE=Path(__file__).resolve().parent
CASES=HERE/'first_use_vectors.rs.in'
INPUTS=(Path(__file__),CASES)
EXPECTED='Both V2 dispatchers matched public writer steps at every cutoff, matched eligible peer tickets, and checked the interleaved worker receipt'
once=parent.previous.joined.once
APPS=parent.publication.APPS

def attach_native(entries):
    for name in APPS:
        p=entries[name][0].with_name('live_mailbox.rs')
        s=p.read_text()
        anchor='    fn honest_first(&mut self,_context:usize,_attempt:usize)'
        s=once(s,anchor,'''    fn public_second(&mut self,_ctx:usize,_body:[u8;48]) {}
'''+anchor)
        old='                self.release.accepted(ctx,send,client);Some(reply)'
        s=once(s,old,'''                self.release.accepted(ctx,send,client);
                let Reply::Second(packet,_) = &reply else { unreachable!() };
                let bytes:[u8;48]=packet.frame[4..].try_into().unwrap();
                assert_eq!(packet.point,bytes[..32]);assert_eq!(packet.tag,bytes[32..]);
                self.release.public_second(ctx,bytes);
                Some(reply)''')
        anchor='    pub fn prepare_peer(&mut self'
        s=once(s,anchor,'''    pub fn first_use_step(&mut self, cursor:&mut issued_outputs::public_second_writer::Cursor,
        action:issued_outputs::public_second_writer::Action,label:owned::Label)
        ->issued_outputs::public_second_writer::Observation {
        use issued_outputs::public_second_writer::Observation;
        let (observed,peer)=super::first_use_writer::step(self.parts.scheduler(),cursor,action,label);
        assert_eq!(matches!(peer,Some(run_custody::Peer::Registered(_))),matches!(&observed,Observation::Claim(true)));
        observed
    }
    pub fn unissued_claim(&mut self,ctx:usize,label:owned::Label)->bool {
        let s=self.parts.scheduler();
        assert!(s.external_phase(ctx).is_none());
        s.take_external(ctx,run_custody::Destination::Registered(label)).is_some()
    }
'''+anchor)
        p.write_text(s)

def fixture(source):
    for app,pred in zip(APPS,('', 'Prediction{request_body:3,response_body:3},')):
        template=parent.vectors.source(app,pred)
        extra=CASES.read_text().replace('APP_CRATE',app).replace('/*prediction*/',pred)
        source=once(source,template,template+'\n'+extra)
    anchor='    predicted::peer_delivery_test::run(&d,&model);'
    return once(source,anchor,anchor+'\n    first_use_cases::run(&d,&model);\n    predicted::first_use_cases::run(&d,&model);\n    println!("'+EXPECTED+'");')
