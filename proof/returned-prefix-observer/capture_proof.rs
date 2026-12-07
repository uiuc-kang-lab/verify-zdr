                if next.active().is_some() {
                    let active=next.active().unwrap();let nh=active.ticket().head();
                    let log=active.ticket().log();
                    assert(log.last()==record);
                    assert(confined_boundary::header_source::writes(nh.wire(),nh.base().len(),log[(log.len()-1) as int]));
                    assert(record.accepted.len()==confined_boundary::header_source::amount(step));
                    assert(nh.done()==h.done()+record.accepted.len());
                }
