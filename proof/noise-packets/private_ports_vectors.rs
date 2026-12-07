use application_scheduler::private_ports::{with_private_ports, ClientPort, Hub};

type PortHub<'id> = Hub<'id,SnowGame,Cofactor,Sha,noise::Primitives,Personal>;

// Public packet helpers are reused from the preceding receiver test. Each one
// gets wire work only, with no client grant or registration authority.
// PUBLIC_HELPERS

fn run() {
    with_private_ports(|factory| {
        let mut pool=Pool::new();
        let scheduler=bootstrap(&mut pool,&[1,0],false);
        let (mut hub,registrar):(PortHub<'_>,_)=factory.bind(scheduler);
        let ids=[*b"second-B",*b"first--A"];
        assert!(registrar.admit(&mut hub,&mut pool,1,1,Personal(0),[0;8],32,8).is_none());
        let first=registrar.admit(&mut hub,&mut pool,1,0,Personal(42),ids[0],32,8).unwrap();
        let second=registrar.admit(&mut hub,&mut pool,0,1,Personal(27),ids[1],32,8).unwrap();
        let (mut alice,mut bob)=(first.client,second.client);
        let (serve_a,serve_b)=(first.service,second.service);
        let (wire_a,wire_b)=(first.wire,second.wire);
        assert_eq!((wire_a,wire_b),(0,1));
        // SAME_INSTANCE_CONTROL

        with_private_ports(|inner_factory| {
            let mut inner_pool=Pool::new();
            let nested=bootstrap(&mut inner_pool,&[1,0],false);
            let (mut other,other_registrar):(PortHub<'_>,_)=inner_factory.bind(nested);
            // The two scopes now have identical addresses, request IDs, inputs
            // and integer indices. Lifetime separation is the decisive check.
            let inner=other_registrar.admit(&mut other,&mut inner_pool,1,0,Personal(42),ids[0],32,8).unwrap();
            assert_eq!(inner.wire,wire_a);
            // NESTED_CONTROL
            assert!(matches!(inner.client.submit(&mut other,&[42]),Outcome::Applied(true)));
        });
        // Possession, not a variable's name, determines its private endpoint.
        std::mem::swap(&mut alice,&mut bob);
        assert!(matches!(alice.submit(&mut hub,&[27]),Outcome::Applied(true)));
        assert!(matches!(bob.submit(&mut hub,&[42]),Outcome::Applied(true)));
        let requests=send_both(&mut hub,Side::Client);
        for k in [wire_b,wire_a] {flush(&mut hub,k,Side::Client,true);}
        read_both(&mut hub,Side::Server,&requests);
        serve_b.serve(&mut hub,ReleaseMode::Record);
        serve_a.serve(&mut hub,ReleaseMode::Record);
        let responses=send_both(&mut hub,Side::Server);
        for k in [wire_b,wire_a] {flush(&mut hub,k,Side::Server,true);}
        read_both(&mut hub,Side::Client,&responses);
        for k in [wire_a,wire_b] {hub.public(k).finish();}
        assert!(alice.deliver(&mut hub).is_none() && bob.deliver(&mut hub).is_none());
        let receipts=send_both(&mut hub,Side::Client);
        flush(&mut hub,wire_a,Side::Client,true);
        // Alice now owns B's handle: she cannot collect A's released record.
        assert!(alice.deliver(&mut hub).is_none());
        let a=bob.deliver(&mut hub).unwrap();
        assert_eq!(a.record,[&[2u8][..],&ids[0],&[0,42]].concat());
        assert!(bob.deliver(&mut hub).is_none());
        flush(&mut hub,wire_b,Side::Client,true);
        // Row A was consumed. Complete B's public service receipt explicitly.
        let mut offset=0;
        while let Some(n)=hub.public(wire_b).next(Side::Server,false){
            let end=offset+n.min(4);
            assert!(matches!(hub.public(wire_b).wire(Side::Server,Event::Read(Transfer::Progress(&receipts[wire_b][offset..end]))),
                             (Outcome::Applied(true),None)));
            offset=end;
        }
        assert_eq!(offset,receipts[wire_b].len());
        assert!(matches!(hub.public(wire_b).wire(Side::Server,Event::Dispatch),(Outcome::Applied(true),Some(_))));
        let b=alice.deliver(&mut hub).unwrap();
        assert_eq!(b.record,[&[2u8][..],&ids[1],&[0,27]].concat());
        assert!(alice.deliver(&mut hub).is_none());
    })
}
// MODULE_CONTROL
fn main() {run();println!("three admitted private clients in two nested scopes, swapped live handles, two distinct flush-gated deliveries");}
