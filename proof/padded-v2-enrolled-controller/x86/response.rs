
// The public signal picks the enrolled request or response on one fixed router.
struct ResponseRoute;
impl serial_route::Callbacks<'static, FixtureRow, Action> for ResponseRoute {
    fn rules(&self) -> serial_route::Rules { unreachable!("erased router specification") }
    fn owns(&self) -> FnSpec<(Seq<dynamic_emission::Move>,), bool> { unreachable!("erased move history") }
    fn calls(&self) -> serial_route::Calls { unreachable!("erased callback count") }

    fn designate(&mut self, _: &[Row<'static, FixtureRow>], _: &[u8], index: usize) -> bool {
        assert_eq!(index, 0);
        false
    }
    fn request(&mut self, _: &[Row<'static, FixtureRow>], signal: &[u8], _: &Action) -> Option<usize> {
        (signal == b"request").then_some(0)
    }
    fn response(&mut self, _: &[Row<'static, FixtureRow>], signal: &[u8], _: &Action) -> Option<usize> {
        assert_eq!(signal, b"response");
        Some(0)
    }
    fn fallback(&mut self, _: &[Row<'static, FixtureRow>], _: &[u8], _: &Action, _: Slot,
                _: Ghost<Seq<dynamic_emission::Move>>) -> Offer<'static> {
        panic!("unexpected fallback on a routed action")
    }
}

fn response_turn(seat: &mut Seat, router: &mut Lazy<ResponseRoute>) -> (Decision<'static>, CutWork) {
    let (decision, work, _) = seat.advance::<_, _, FixtureHash, FixtureCrypto, ()>(
        router, &Action::Request, b"response", None, Ghost::assume_new(), Ghost::assume_new(),
        Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(),
    );
    (decision, work)
}

fn response_cases() {
    for (word, limit, enabled) in [(u64::MAX, None, true), (4, Some(5), true),
                                  (5, Some(5), false), (0, Some(0), false)] {
        for accepted in [false, true] {
            let fuel = 6;
            let storage = (0..fuel).map(|_| Row { signal: &[], event: Event::Application(&ROW) }).collect();
            let mut seat = Seat::start::<()>(storage, word, limit, fuel, Ghost::assume_new(), Ghost::assume_new()).unwrap();
            let mut router = Lazy::start(ResponseRoute);
            for marking in [true, false] {
                let (decision, _, _) = seat.advance::<_, _, FixtureHash, FixtureCrypto, ()>(
                    &mut router, &Action::Launch, &[], None, Ghost::assume_new(), Ghost::assume_new(),
                    Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(),
                );
                if marking {
                    assert!(matches!(decision, Decision::Mark { index: 0, corrupt: false }));
                } else {
                    assert!(matches!(decision, Decision::Honest));
                }
            }
            let (early, work) = response_turn(&mut seat, &mut router);
            assert!(matches!(early, Decision::Public) && !work.attempt);
            let (fd, mut writer) = pipe(NONBLOCK);
            writer.write_all(&record(accepted)).unwrap();
            let mut source = LinuxSource::new(fd).unwrap();
            let mut ingress = Ingress::start(ADDRESS);
            let (disposition, result) = ingress.stock::<_, _, _, _, FixtureHash, FixtureCrypto, ()>(
                &mut source, ADDRESS, &mut seat, &mut router, &Action::Request, b"request", None,
                Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(),
            );
            source.finish(&disposition);
            assert!(matches!(disposition, Disposition::Read(PollStatus::Open)));
            assert_request(result.map(|(decision, work, _)| (decision, work)), accepted);
            let (response, work) = response_turn(&mut seat, &mut router);
            assert!(matches!(response, Decision::Send { flow: Flow::Response, enabled: bit } if bit == enabled));
            assert!(work.response && work.own && work.attempt == enabled);
            let (repeat, work) = response_turn(&mut seat, &mut router);
            assert!(matches!(repeat, Decision::Public) && !work.attempt);
        }
    }
    println!("response_before_request=public threshold_and_one_shot=checked");
}
