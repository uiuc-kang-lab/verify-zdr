use issued_inputs::{Cursor,Fields,Submission};
use issuer_submission::{admit_context,admit_responder};
use query_driver::{Address,Input};
use vstd::prelude::*;

verus! {
fn raw<'a>(port:Input,address:Address,fields:Fields<'a>)->Submission<'a> {
    // Malformed external inputs need no faithful ghost premise for the shape check.
    Submission{port,address,fields,origin:Ghost((query_driver::Call{channel:port,context:0,session:0},wire_origin::Payload::Start))}
}
}

fn main() {
    let max=usize::MAX as u128+1;
    let nonce=[44;32];
    let point=[29;32];
    let tag=[16;16];
    for index in [0,1,2,5,max-1,max,max+1,u128::MAX] {
        for cursor in [Cursor::Genesis,Cursor::NextResponder(0),Cursor::NextResponder(1),Cursor::NextResponder(4),Cursor::NextResponder(index.saturating_sub(1))] {
            let call=raw(Input::Context,Address::Context(index),Fields::Issue(cursor,&nonce));
            let expected=(1..=max).contains(&index) && (if index==1 {cursor==Cursor::Genesis} else {cursor==Cursor::NextResponder(index-1)});
            let admitted=admit_context(&call);
            assert_eq!(admitted.is_some(),expected);
            if let Some(c)=admitted {
                let (ctx,chosen)=c.parts();
                assert_eq!(ctx as u128+1,index);assert_eq!(chosen,nonce);
            }
            assert!(admit_responder(&call).is_none());
        }
        for session in [0,1,2,u128::MAX] {
            for plen in [0,31,32] {
                for tlen in [0,15,16] {
                    let call=raw(Input::ResponderFlight,Address::Session(index,session),Fields::Peer(&point[..plen],&tag[..tlen]));
                    let admitted=admit_responder(&call);
                    assert_eq!(admitted.is_some(),(1..=max).contains(&index)&&session==1&&plen==32&&tlen==16);
                    if let Some(c)=admitted {
                        let (ctx,first)=c.parts();
                        assert_eq!(ctx as u128+1,index);assert_eq!(&first[..32],&point);assert_eq!(&first[32..],&tag);
                    }
                    assert!(admit_context(&call).is_none());
                }
            }
        }
    }
    let wrong=[
        raw(Input::Context, Address::Root, Fields::Issue(Cursor::Genesis,&nonce)),
        raw(Input::Context, Address::Session(1,1),Fields::Issue(Cursor::Genesis,&nonce)),
        raw(Input::Context, Address::Context(1), Fields::Peer(&point,&tag)),
        raw(Input::Prologue, Address::Context(1), Fields::Issue(Cursor::Genesis,&nonce)),
        raw(Input::InitiatorFinish,Address::Session(1,1),Fields::Peer(&point,&tag)),
        raw(Input::ResponderFlight,Address::Context(1),Fields::Peer(&point,&tag)),
        raw(Input::ResponderFlight,Address::Session(1,1),Fields::Unit),
    ];
    for input in wrong {
        assert!(admit_context(&input).is_none() && admit_responder(&input).is_none());
    }
    println!("335 raw submissions matched the Context and ResponderFlight admission rules");
}
