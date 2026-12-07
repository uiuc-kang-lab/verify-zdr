//! The fresh run's current response is sealed by the raw provider enrolled on that session.
use crate::{fresh_publication as fresh,provider_origin,selected_provider::Port,source_publication as raw};
use confined_boundary::{client::Primitives,composition::Handler,policy::Policy,prompt::Source};
use ideal_port_boundary::{noise_nk,source_transport_handoff::{Pair,Phase}};
#[cfg(verus_keep_ghost)]
use ideal_port_boundary::composition::Transport;
use issued_outputs::RawPort;
use owned_application::selected_producer::Selected;
use run_custody::ApplicationRoute;
use vstd::prelude::*;

verus! {

pub fn run<'p,'a,'b,C:Primitives,P:noise_nk::Primitives,G:RawPort,R:ApplicationRoute,
    X:Primitives,F:FnMut()->bool,S:Source>(
    game:Port<P,G>,route:R,handler:Selected<'a,X,F>,checker:C,policy:Policy<'p>,nonce:[u8;32],source:S,
)->(out:fresh::End<'p,'a,'b,C,Port<P,G>,R,X,F>)
    requires game.sent().len()==0,route.configured(),handler.ready(),crate::budget::table_bound(),
    ensures out.app.valid(),
        out.trace@.is_some()==(out.stage is Issued), !(out.stage is NotDue), !(out.stage is MissingEndpoint),
        fresh::vote(out.issued)==(out.trace@ matches Some(e) && e.key.0.0.log().len()<out.app.raw().len()),
        out.trace@ matches Some(e) ==> ({
            let o=out.origin@.unwrap().order;let before=e.key.0.0;
            let msg=before.pending(0).unwrap().bytes();let xs=out.app.raw();let i=o.cut().len()-1;
            let provider=out.app.hub().clients().run().relay().oracle().lower().provider();
            &&& xs==provider.sent() && 0<=i && i+2==before.log().len() && i+2<=xs.len()<=i+3
            &&& provider_origin::request(xs[i],o) && provider_origin::receive(xs[i+1],o)
            &&& o.ep().context==0 && o.ep().attempt==0
            &&& provider.enrolled().is_some()
            &&& o.cut()[o.first()].2 matches wire_origin::Answer::First(f)
                && provider.enrolled().unwrap().client().transcript()==seq![f@,o.ep().second@]
            &&& xs.len()==i+3 ==> ({
                let ct=xs[i+2].1.unwrap()->Response_1@;
                &&& raw::raw_length(e,0)==Some(msg.len()+16) && provider.enrolled().is_some()
                &&& exists|pair:Pair<P>| pair.valid() && pair.stable_keys(&provider.enrolled().unwrap())
                    && pair.stage()==Phase::ResponseOnWire && #[trigger] pair.on_wire()==Some((msg,ct))
            })
        }),
{
    let out=fresh::run(game,route,handler,checker,policy,nonce,source);
    proof {
        if let Some(e)=out.trace@ {
            let o=out.origin@.unwrap().order;let before=e.key.0.0;
            let msg=before.pending(0).unwrap().bytes();let xs=out.app.raw();let i=o.cut().len()-1;
            let port=out.app.hub().clients().run().relay().oracle().lower().provider();
            provider_origin::chain(e,o);
            assert(xs==port.sent());
            port.first_finish(o.first(),o.finish());
            assert(o.ep().second@.take(32)+o.ep().second@.skip(32) =~= o.ep().second@);
            port.request_address(i);
            assert(o.ep().context==0 && o.ep().attempt==0);
            if xs.len()==i+3 {
                port.first_response(i,o.ep().context,o.ciphertext(),msg);
                assert(raw::appended(before.log(),xs)==Some(xs[i+2]));
                assert(raw::raw_length(e,0)==Some(msg.len()+16));
            } else {
                assert(raw::appended(before.log(),xs).is_none());
                assert(raw::raw_length(e,0).is_none());
            }
        }
    }
    out
}
}
