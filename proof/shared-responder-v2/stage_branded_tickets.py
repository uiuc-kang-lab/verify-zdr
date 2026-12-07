"""Preserve the registered loan through the client, request ticket, and actual socket answer."""
from pathlib import Path
import check_socket_origin as origin
from stage_certified_answer import APPS

HERE = Path(__file__).resolve().parent
TICKET = HERE / 'external_ticket.rs.in'
VECTORS = HERE / 'external_ticket_vectors.rs.in'
OWNERSHIP = HERE / 'branded_ticket_ownership.py'
INPUTS = (Path(__file__), TICKET, VECTORS, OWNERSHIP)
EXPECTED = 'Independent registered loans minted identical request ciphertext and retained distinct ticket lifetimes'
once = origin.joined.once


def block(src, start, stop):
    if src.count(start) != 1:
        raise ValueError('different source for ' + start)
    left = src.index(start)
    return src[left:src.index(stop, left)]


def attach(entries):
    p = entries['confined_boundary'][0].with_name('effects.rs')
    text = p.read_text()
    text = once(text, 'pub struct ExternalClient<K:nk::Primitives>{',
                TICKET.read_text() + "\npub struct ExternalClient<'run,K:nk::Primitives>{\n    run:SourceBrand<'run>,")
    text = once(text, 'impl<K:nk::Primitives> ExternalClient<K>{', "impl<'run,K:nk::Primitives> ExternalClient<'run,K>{")
    text = once(text, 'ExternalClient<K>)>)', "ExternalClient<'run,K>)>)")
    text = once(text, 'let client=ExternalClient{ctx,label:p.label,', 'let client=ExternalClient{run:self.brand,ctx,label:p.label,')

    original = block(text, '    pub fn ticket(self,id:', "\n}\nimpl<'run,K:nk::Primitives> ExternalInitiator")
    scoped = once(original, 'Option<Ticket<K>>', "Option<ExternalTicket<'run,K>>")
    start, body = scoped.split('\n    {\n')
    start = once(start, 'v matches Some(t) ==> t.minted()', 'v matches Some(bound) ==> ({let t=bound.ticket();\n            &&& bound.context()==self.address().0\n            &&& t.minted()')
    start = once(start, 't.sealed().len()==25+body.len(),', 't.sealed().len()==25+body.len()\n        }),')
    body = once(body, 'mint_registered(self.label,self.session,self.first,self.second,self.channel,self.request,id,body)',
                'let ticket=mint_registered(self.label,self.session,self.first,self.second,self.channel,self.request,id,body)?;\n        Some(ExternalTicket{ctx:self.ctx,ticket,run:self.run})')
    text = once(text, original, start + '\n    {\n' + body)

    # Share the original worker, including its refusal checks and consumption law.
    original = block(text, '    pub fn grant_packet<D:nk::Primitives>', '\n}')
    sig, body = original.split('\n    {\n')
    sig = once(sig, 'grant_packet<D:nk::Primitives>(mut self,ctx:usize,t:Ticket<D>', "grant_request<D:nk::Primitives>(self,ctx:usize,subject:PacketTicket<'run,D>")
    sig = once(sig, 't.minted(),', 'subject.ticket().minted(),')
    sig = once(sig, 'let before=self.finished().worker();', 'let t=subject.ticket();let before=self.finished().worker();')
    sig = once(sig, 'let admitted=ctx==', 'let admitted=subject.for_context(ctx) && ctx==')
    result = """        let ticket=match subject {
            PacketTicket::Ordinary(t)=>t,
            PacketTicket::External(t)=>{
                if t.ctx!=ctx {return (None,Ghost(self.completed.worker));}
                t.ticket
            },
        };
        self.grant_packet(ctx,ticket,owner,session,first,second,wire,opened)
    }"""
    text = once(text, original, original + '\n' + sig + '\n    {\n' + result)
    p.write_text(text)

    p = entries['external_continuation'][0]
    text = p.read_text()
    original = block(text, "    pub fn answer_certified<'run,", '\n}\n}')
    sig, body = original.split('\n    {\n')
    lower = once(sig, "fn answer_certified<'run,", "fn answer_request<'run,")
    lower = once(lower, 't:enrollment::Ticket<D>', "subject:enrollment::PacketTicket<'run,D>")
    lower = once(lower, 't.minted(),', 'subject.ticket().minted(),')
    lower = once(lower, 'let p=self;let v=cert.finished();', 'let t=subject.ticket();let p=self;let v=cert.finished();')
    lower = once(lower, 'let admitted=p.state()==', 'let admitted=subject.for_context(p.epoch().context()) && p.state()==')
    body = once(body, 'let ghost before=cert.finished().worker();', 'let ghost t=subject.ticket();let ghost before=cert.finished().worker();')
    body = once(body, 'cert.grant_packet(p.assignment.context,t,', 'cert.grant_request(p.assignment.context,subject,')
    old = once(sig, 'mut primitive:A', 'primitive:A') + '\n    {\n        self.answer_request(slot,primitive,cert,enrollment::PacketTicket::Ordinary(t))\n    }'
    p.write_text(once(text, original, old + '\n' + lower + '\n    {\n' + body))

    for name in APPS:
        p = entries[name][0].with_name('protected_enrollment.rs.in')
        text = p.read_text()
        original = block(text, '    fn answer<A:nk::Primitives,D:nk::Primitives>(self,primitive:A,t:owned::Ticket<D>)', '\n}')
        external = once(original, 'fn answer<A:', 'fn answer_external<A:')
        external = once(external, 't:owned::Ticket<D>', "ticket:owned::ExternalTicket<'run,D>")
        external = once(external, 't.minted(),', 'ticket.ticket().minted(),')
        external = once(external, 'let p=self.peer;let c=self.source.certificate();', 'let t=ticket.ticket();let p=self.peer;let c=self.source.certificate();')
        external = once(external, 'let admitted=p.state() is Ready', 'let admitted=ticket.context()==self.source.address().1 && p.state() is Ready')
        external = once(external, 'self.peer.answer_certified(self.source.slot,primitive,self.source.auth,t)',
                        'self.peer.answer_request(self.source.slot,primitive,self.source.auth,owned::PacketTicket::External(ticket))')
        p.write_text(once(text, original, original + '\n' + external))


def attach_native(entries):
    for name in APPS:
        path = entries[name][0].with_name('live_mailbox.rs')
        src = once(path.read_text(), 'ticket: owned::Ticket<T>,', "ticket: owned::ExternalTicket<'run, T>,")
        path.write_text(once(src, 'self.inner.answer(primitive, ticket)', 'self.inner.answer_external(primitive, ticket)'))


def fixture(source):
    # Each application builds its own live Split implementation inside its fresh run.
    for old, new in (
        ('    type Clients = Rc<', "    type Clients<'run> = Rc<"),
        ('owned::ExternalClient<noise::Primitives>', "owned::ExternalClient<'run,noise::Primitives>"),
        ('        clients: Clients,', "        clients: Clients<'run>,"),
        ('            let clients: Clients = Default::default();', "            let clients: Clients<'_> = Default::default();"),
    ):
        if source.count(old) != len(APPS):
            raise ValueError('different live mailbox source ' + old)
        source = source.replace(old, new)
    source = once(source, 'mod predicted {', VECTORS.read_text() + '\nmod predicted {')
    anchor = '    external_client_cases(&d);'
    return once(source, anchor, f'    external_ticket_brand_cases(&d);\n    println!("{EXPECTED}");\n' + anchor)


CONTROLS = (
    ('spend_external_ticket_in_other_context','confined_boundary','effects.rs','effects::measured_prelude::owned',
     'SourceAuthorized::grant_request','if t.ctx!=ctx {return (None,Ghost(self.completed.worker));}', 'if false {return (None,Ghost(self.completed.worker));}'),
    ('replace_registered_ticket_context','confined_boundary','effects.rs','effects::measured_prelude::owned',
     'ExternalClient::ticket','Some(ExternalTicket{ctx:self.ctx,ticket,run:self.run})','Some(ExternalTicket{ctx:0,ticket,run:self.run})'),
)
