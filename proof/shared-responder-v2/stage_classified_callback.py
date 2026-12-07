"""Drive the registered callback from the single V2 port's normalized first-publication history."""
from pathlib import Path
import check_registered_dispatch as parent
HERE=Path(__file__).resolve().parent
SOURCE=HERE/'classified_reply.rs'
CASES=HERE/'classified_callback_vectors.rs.in'
CLIENT=HERE/'classified_client_output.rs.in'
CALLBACK=HERE/'classified_exchange.rs.in'
once=parent.previous.joined.once
APPS=parent.certified.APPS
INPUTS=(Path(__file__),SOURCE,CLIENT,CALLBACK,CASES)
EXPECTED='Both dispatchers classified prior honest outputs before socket flushes and withheld unowned external releases'

def attach(entries):
    root=entries['issued_outputs'][0].with_name('issuer_replies.rs')
    marker='use super::*;'
    source=root.read_text();link='&&& old(self).mode()==Command::Respond(v.id(),offered)'
    source=once(source,link,link+' && offered.address().0==v.id()')
    root.write_text(once(source,marker,'#[path="classified_reply.rs"]\npub mod classified_reply;\n'+marker))
    root.with_name(SOURCE.name).write_text(SOURCE.read_text())

def attach_native(entries):
    for app in APPS:
        path=entries[app][0].with_name('live_mailbox.rs');code=path.read_text()
        code=once(code,'use super::source_join::{Host, Split};','use super::source_join::Host;\nuse issued_outputs::issuer_mailbox::issuer_replies::classified_reply::Classified;')
        code=once(code,"type Link<'run", CALLBACK.read_text()+"\ntype Link<'run")
        if code.count('L: Split,')!=3:raise ValueError('different live callback bounds')
        code=code.replace('L: Split,',"L: Callback<'run,K>,")
        start='            (Input::ResponderFlight, _, _) => {';end='            _ => None,'
        old=code[code.index(start):code.index(end)]
        if 'self.release.external(ctx, key, first, second)' not in old:raise ValueError('different raw responder callback')
        code=once(code,old,'''            (Input::InitiatorFirst, Address::Session(i,j), Fields::Unit) => {
                let ctx=usize::try_from(i.checked_sub(1)?).ok()?;
                let attempt=usize::try_from(j.checked_sub(1)?).ok()?;
                let first=self.release.honest_first(ctx,attempt)?;
                Some(Reply::First(issued_outputs::Packet{point:first[..32].try_into().ok()?,tag:first[32..].to_vec(),frame:frame(&first)}))
            }
''')
        site='    fn exchange(&mut self, raw: &Submission';code=once(code,site,'''    fn exchange_at(&mut self, raw:&Submission<'_>, past:&issued_outputs::first_publications::History)->Option<Reply> {
        if raw.port!=Input::ResponderFlight{return self.exchange(raw);}
        match self.link.borrow_mut().classified::<L::Projection>(raw,past)? {
            Classified::Protected(reply)=>Some(reply),
            Classified::Unpublished(flight)=>{
                let ctx=flight.context();let peer=self.release.registered(ctx)?;
                let (reply,send,client)=flight.registered(peer)?;
                self.release.accepted(ctx,send,client);Some(reply)
            }
        }
    }
'''+site)
        anchor='    pub fn prepare_peer(&mut self';code=once(code,anchor,CLIENT.read_text()+'\n'+anchor);path.write_text(code)


def native_manifest(cargo):
    p=cargo/'Cargo.toml';anchor='sha2="=0.10.9"';p.write_text(once(p.read_text(),anchor,anchor+'\ncurve25519-dalek={version="=4.1.3",default-features=false}'))


def fixture(source):
    proto=parent.replies.VECTORS.read_text()
    for app,prediction in zip(APPS,('', 'Prediction{request_body:3,response_body:3},')):
        old=proto.replace('APP_CRATE',app).replace('/*prediction*/',prediction)
        new=CASES.read_text().replace('APP_CRATE',app).replace('/*prediction*/',prediction)
        source=once(source,old,new)
    # Reuse the retained clients already owned by the registered interleaved schedule.
    old="    impl<'run> source::Split for Release<'run> {"
    for app in APPS:
        index=source.index(old);stop=source.index('    #[derive(Default)]',index)
        src=source[index:stop]
        if 'let start = self.waiting.borrow_mut().remove(&ctx).unwrap();' not in src or 'Status::Leak(receive, send)' not in src:
            raise ValueError('different registered client fixture')
        source=source[:index]+'''    impl<'run> live::Callback<'run,noise::Primitives> for Release<'run> {
        type Projection=Cofactor;
        fn registered(&mut self,ctx:usize)->Option<owned::ExternalInitiator<'run,noise::Primitives>>{
            self.waiting.borrow_mut().remove(&ctx)
        }
        fn accepted(&mut self,ctx:usize,send:[u8;32],client:owned::ExternalClient<'run,noise::Primitives>){
            assert!(self.clients.borrow_mut().insert(ctx,(client,send)).is_none());
            self.at.borrow_mut().push(ctx);
        }
    }
'''+source[stop:]
    # This public four-bit Dalek projection also appears in the previous qualified flight-history fixture.
    source=once(source,'mod predicted {','''struct Cofactor;
impl issued_outputs::prior_membership::PublicProjection for Cofactor {
    fn project(key:[u8;32])->[u8;32]{curve25519_dalek::montgomery::MontgomeryPoint(key).mul_bits_be([true,false,false,false].into_iter()).to_bytes()}
}
mod predicted {''')
    marker=f'    println!("{parent.replies.EXPECTED}");'
    return once(source,marker,marker+f'\n    println!("{EXPECTED}");')

DELTAS={'issued_outputs':3}
MODULE='issuer_mailbox::issuer_replies::classified_reply'
CONTROLS=(
    ('reverse_actual_callback_membership','issued_outputs',SOURCE.name,MODULE,'Mail::classified',
     'if hit {Some(Classified::Protected','if !hit {Some(Classified::Protected'),
    ('exchange_classified_client_keys','issued_outputs',SOURCE.name,MODULE,'Unpublished::registered',
     'self.flight.finish(Status::Leak(receive,send))','self.flight.finish(Status::Leak(send,receive))'),
    ('classify_complete_different_context','issued_outputs',SOURCE.name,MODULE,'Unpublished::registered',
     'peer.complete(ctx,key,first,second)?','peer.complete(0,key,first,second)?'),
)
