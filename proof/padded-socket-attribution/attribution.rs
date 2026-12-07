verus! {
pub enum Attribution {
    Missing,
    Unique(usize),
    Ambiguous(usize, usize),
}

// This is an experiment-side comparison on completed peers.
pub fn attribute<I:Io,J:Io,P:Primitives>(
    client:&ClientPeer<I,P>, services:&[ServicePeer<J,P>]
) -> (result:Attribution)
    ensures match result {
        Attribution::Missing => forall|i:int| 0 <= i < services.len() ==>
            !client.witness().same(&services[i].witness()),
        Attribution::Unique(j) => j < services.len() && client.witness().same(&services[j as int].witness())
            && forall|i:int| 0 <= i < services.len() && client.witness().same(&services[i].witness()) ==> i == j,
        Attribution::Ambiguous(j,k) => j < k < services.len()
            && client.witness().same(&services[j as int].witness()) && client.witness().same(&services[k as int].witness())
            && services[j as int].witness().session().key == services[k as int].witness().session().key,
    },
{
    let mut prior:Option<usize> = None;
    let mut index = 0usize;
    while index < services.len()
        invariant index <= services.len(),
            prior matches Some(j) ==> j < index && client.witness().same(&services[j as int].witness()),
            forall|i:int| 0 <= i < index && client.witness().same(&services[i].witness()) ==> prior == Some(i as usize),
        decreases services.len() - index,
    {
        if client.w.agrees(&services[index].w) {
            if let Some(j) = prior {
                return Attribution::Ambiguous(j,index);
            }
            prior = Some(index);
        }
        index += 1;
    }
    match prior { Some(j) => Attribution::Unique(j), None => Attribution::Missing }
}

pub proof fn attributable<I:Io,J:Io,P:Primitives>(
    client:&ClientPeer<I,P>, services:Seq<ServicePeer<J,P>>, origin:int, selected:int)
    requires 0 <= origin < services.len(), 0 <= selected < services.len(),
        client.witness().same(&services[origin].witness()), client.witness().same(&services[selected].witness()),
    ensures selected == origin ||
        (services[selected].witness().session().key == services[origin].witness().session().key
         && services[selected].witness().flights() == services[origin].witness().flights()
         && services[selected].witness().document() == services[origin].witness().document()),
{}

// A fork on either side has a concrete public witness even for adaptive peers.
pub proof fn matching_edges<I:Io,J:Io,P:Primitives>(
    clients:Seq<ClientPeer<I,P>>, services:Seq<ServicePeer<J,P>>,
    c:int, d:int, s:int, t:int)
    requires 0 <= c < clients.len(), 0 <= d < clients.len(),
        0 <= s < services.len(), 0 <= t < services.len(),
        clients[c].witness().same(&services[s].witness()),
        clients[d].witness().same(&services[t].witness()),
    ensures c == d && s != t ==> services[s].witness().session().key == services[t].witness().session().key,
        s == t && c != d ==> clients[c].witness().nonce() == clients[d].witness().nonce()
            && clients[c].witness().flights() == clients[d].witness().flights(),
{}

pub proof fn draw_origin<I:Io,J:Io,P:Primitives>(
    client:&ClientPeer<I,P>, services:Seq<ServicePeer<J,P>>, issued:Seq<int>,
    draws:Seq<[u8;32]>, origin:int, selected:int)
    requires issued.len() == services.len(), 0 <= origin < services.len(),
        0 <= selected < services.len(), selected != origin,
        client.witness().same(&services[origin].witness()),
        client.witness().same(&services[selected].witness()),
        forall|i:int| 0 <= i < services.len() ==> 0 <= #[trigger] issued[i] < draws.len()
            && services[i].witness().session().key == draws[issued[i]],
    ensures issued[origin] == issued[selected] ||
        (issued[origin] != issued[selected] && draws[issued[origin]] == draws[issued[selected]]),
{
    attributable(client, services, origin, selected);
}
}
