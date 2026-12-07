// Uses the pinned peer setup and partial-frame helpers of the two-peer fixtures.
use ports::first_read_pool::flight_stream::flight_history::Origin;

#[derive(Clone,Copy,PartialEq,Debug)]
enum Route { Intact, CrossRequest, AlterRequest, CrossResponse, AlterResponse }

fn run(route:Route) {
    let mut pool=Pool::new();
    let contexts=[1,0];
    let mut machine=bootstrap(&mut pool,&contexts,false);
    let mut requests=[Vec::new(),Vec::new()];
    let mut responses=[Vec::new(),Vec::new()];
    let id=[0u8;8];
    assert_eq!(machine.observed_origin(4),None);
    for a in [0,1] {
        let record=[&[1][..],&id,b"same ID"].concat();
        assert!(matches!(machine.step(Side::Client,a,Event::SendRecord(record,false)),Outcome::Applied(true)));
        requests[a]=send_frame(&mut machine,Side::Client,a);
    }
    assert_eq!(machine.observed_origin(3),None);
    assert_eq!(machine.observed_origin(4),None);
    for a in [1,0] {
        let source=if a==0 && route==Route::CrossRequest {1} else {a};
        let mut frame=requests[source].clone();
        if a==0 && route==Route::AlterRequest { *frame.last_mut().unwrap()^=1; }
        receive_frame(&mut machine,Side::Server,contexts[a],&frame);
    }
    assert_eq!(machine.observed_origin(4),Some(Origin::Unique(3)));
    let invalid_request=matches!(route,Route::CrossRequest|Route::AlterRequest);
    let request_origin=if invalid_request {Origin::Missing} else {Origin::Unique(2)};
    assert_eq!(machine.observed_origin(5),Some(request_origin));
    if invalid_request {return;}
    for a in [0,1] {
        let record=[&[2][..],&id,&[0],b"answer"].concat();
        assert!(matches!(machine.step(Side::Server,contexts[a],Event::SendRecord(record,false)),Outcome::Applied(true)));
        responses[a]=send_frame(&mut machine,Side::Server,contexts[a]);
    }
    for a in [1,0] {
        let source=if a==0 && route==Route::CrossResponse {1} else {a};
        let mut frame=responses[source].clone();
        if a==0 && route==Route::AlterResponse { *frame.last_mut().unwrap()^=1; }
        receive_frame(&mut machine,Side::Client,a,&frame);
    }
    assert_eq!(machine.observed_origin(4),Some(Origin::Unique(3)));
    assert_eq!(machine.observed_origin(8),Some(Origin::Unique(7)));
    let invalid_response=matches!(route,Route::CrossResponse|Route::AlterResponse);
    assert_eq!(machine.observed_origin(9),Some(if invalid_response {Origin::Missing} else {Origin::Unique(6)}));
    assert_eq!(machine.observed_origin(10),None);
}

fn main() {
    for route in [Route::Intact,Route::CrossRequest,Route::AlterRequest,Route::CrossResponse,Route::AlterResponse] {
        run(route);
        println!("{route:?}");
    }
}
