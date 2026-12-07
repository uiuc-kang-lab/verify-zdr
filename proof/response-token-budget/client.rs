//! A campaign fixes its public ceiling before constructing the private CLI reader.
use cli_input::{Cut, Reader, MAX_INPUT, MAX_TOKENS};
use confined_boundary::{offer, prompt::Source, records};
use vstd::prelude::*;

verus! {

pub struct Campaign {
    ceiling: u32,
}

impl Campaign {
    pub closed spec fn upper(&self) -> u32 { self.ceiling }

    pub fn new(ceiling: u32) -> (out: Option<Self>)
        ensures out.is_some() == (1 <= ceiling <= MAX_TOKENS),
            out matches Some(c) ==> c.upper() == ceiling,
    {
        if ceiling == 0 || ceiling > MAX_TOKENS as u32 { None }
        else { Some(Self { ceiling }) }
    }

    pub fn default_profile() -> (out: Self)
        ensures out.upper() == MAX_TOKENS,
    { Self { ceiling: MAX_TOKENS as u32 } }

    pub fn one_token() -> (out: Self)
        ensures out.upper() == 1,
    { Self { ceiling: 1 } }

    pub fn public_ceiling(&self) -> (out: u32)
        ensures out == self.upper(),
    { self.ceiling }

    /// Invalid CLI budgets still follow the genuine reader's rejection path.
    /// A narrower campaign constrains the participating environment's valid choices.
    pub open spec fn includes(&self, tokens: usize) -> bool {
        1 <= self.upper() <= MAX_TOKENS
            && (1 <= tokens <= MAX_TOKENS ==> tokens <= self.upper())
    }

    pub fn reader<S: Source>(&self, input: S, tokens: usize) -> (out: Reader<S>)
        requires self.includes(tokens),
        ensures out.source() == input, out.tokens() == tokens, out.events().len() == 0,
            self.includes(out.tokens()),
    { Reader::new(input, tokens) }

    /// Private input operation. It returns the original CLI outcome, including every refusal.
    pub fn read<S: Source>(&self, reader: &mut Reader<S>) -> (out: Option<Vec<u8>>)
        requires self.includes(old(reader).tokens()),
        ensures self.includes(final(reader).tokens()), final(reader).tokens() == old(reader).tokens(),
            final(reader).events().len() == old(reader).events().len() + 1,
            ({
                let c = final(reader).events().last();
                &&& c.tokens == old(reader).tokens()
                &&& final(reader).events() == old(reader).events().push(c)
                &&& cli_input::read_return(old(reader).source(), final(reader).source(), c)
                &&& c.record() == (match out { Some(b) => Some(b@), None => None })
                &&& out matches Some(b) ==> (
                    records::inference_request_valid(b@, MAX_INPUT, self.upper())
                    && records::token_count(b@) == c.tokens
                )
            }),
    {
        let out = reader.read();
        proof {
            let c = reader.events().last();
            if let Some(b) = &out {
                assert(c.record() == Some(b@));
                assert(1 <= c.tokens <= MAX_TOKENS);
                returned_body(c, b@, self.upper());
            }
        }
        out
    }
}

/// Also applies to genuine returned cuts obtained through either private prompt scheduler.
pub proof fn returned_body(cut: Cut, body: Seq<u8>, upper: u32)
    requires cut.record() == Some(body), cut.tokens <= upper <= MAX_TOKENS,
    ensures records::inference_request_valid(body, MAX_INPUT, upper),
        records::inference_request_valid(body, MAX_INPUT, MAX_TOKENS as u32),
        records::token_count(body) == cut.tokens,
        body.skip(8) == cut.bytes,
{
    let n = cut.tokens as u32;
    let w = offer::word_bytes(n);
    assert(n == ((n >> 24) as u8 as u32)*16777216u32 + ((n >> 16) as u8 as u32)*65536u32
        + ((n >> 8) as u8 as u32)*256u32 + (n as u8 as u32)) by(bit_vector);
    reveal_byteslit(b"ZNR1");
    assert(b"ZNR1"@ =~= seq![90u8,78u8,82u8,49u8]);
    assert(body.take(4) =~= b"ZNR1"@);
    assert(body[0]==90u8 && body[1]==78u8 && body[2]==82u8 && body[3]==49u8);
    assert(body.subrange(4,8) =~= w);
    assert(body.skip(8) =~= cut.bytes);
}

}

use confined_boundary::client::Primitives;
use issued_outputs::RawPort;
use owned_application::{Account, Sessions, borrowed_ideal_receipt::late_private_port::Deferred,
    response_cut_observer::{self, Cut as WireCut}, selected_producer::Selected};
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)]
use crate::{application, budget};

verus! {

/// Take the ordinary source writer sample. A narrower campaign must be linked to
/// the genuine private record held by this socket. The default bound holds for
/// every legal input, even when a prior CLI observation is unavailable.
pub fn sample<'p,'b,'m,C:Primitives,N:RawPort,R:ApplicationRoute,X:Primitives,F:FnMut()->bool>(
    app:&mut Sessions<'p,C,N,R,Selected<'m,X,F>,Deferred<'b>>, campaign:&Campaign,
    socket:usize, count:Option<usize>, private_socket:Option<usize>, Ghost(input):Ghost<Option<Cut>>,
)->(out:(Vec<u8>,bool,Ghost<WireCut<Selected<'m,X,F>>>))
    requires old(app).valid(), budget::table_bound(), 1<=campaign.upper()<=MAX_TOKENS,
        (campaign.upper()<MAX_TOKENS && socket<old(app).seats().len()
         && old(app).seats()[socket as int].account() is Active) ==> (
            input matches Some(c) && campaign.includes(c.tokens)
                && c.record()==old(app).seats()[socket as int].port().body()),
    ensures final(app).valid(), final(app).log()==old(app).log(), ({
        let c=out.2@;
        &&& c.valid::<C>() && c.socket==socket && c.count==count && c.poll==private_socket
        &&& c.bytes==out.0@ && c.reply.is_some()==out.1
        &&& c.work==response_cut_observer::active_at(old(app).seats(),socket)
        &&& c.initial_header() ==> ({
            let r=c.work.unwrap().response().unwrap();
            &&& r.produced().bytes().skip(10).len()<=144*campaign.upper()
            &&& 26<=r.ciphertext().len()<=26+144*campaign.upper()
            &&& campaign.upper()==1 && count==Some(3usize) ==> out.0@==seq![0u8,0u8,0u8]
        })
    }),
{
    let ghost seats=app.seats();
    let out=response_cut_observer::sample(app,socket,count,private_socket);
    proof {
        let c=out.2@;
        if c.initial_header() {
            let seat=seats[socket as int];
            let w=c.work.unwrap();
            assert(seat.valid::<C>(old(app).log()));
            assert(seat.account()==Account::Active(w));
            if campaign.upper()<MAX_TOKENS {
                let p=seat.port();
                assert(p.submissions().len()>0);
                assert(p.submissions().last()==(w.order().id(),w.order().request().skip(9)));
                let q=w.order().request().skip(9);
                assert(p.body()==Some(q));
                let raw=input.unwrap();
                assert(raw.record()==Some(q));
                returned_body(raw,q,campaign.upper());
            }
            assert(application::within(w.order().request(),campaign.upper() as nat));
            application::addressed_header::<C,X,F>(c,campaign.upper() as nat);
        }
    }
    out
}

}
