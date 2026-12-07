            crate::ownership::ids(final(self).lanes())==crate::ownership::ids(old(self).lanes()),
            v is Installed ==> at.0<old(self).lanes().len(),
            v is Stopped ==> final(self).ledger().history().last().private.len()==0 && final(self).ledger().history().last().public.client.len()==0 && final(self).ledger().history().last().public.server.len()==0,
            matches!(v,Out::Stopped|Out::Installed|Out::Delivered(_)) ==> final(self).ledger().history().len()>0,
            op is Raw ==> final(self).ledger().history()==old(self).ledger().history()
                && ((final(self).ledger().failure() matches Some(c::Failure::Finish(_))) ==
                    (old(self).ledger().failure() matches Some(c::Failure::Finish(_))))
                && (v is Header || v is Quiet),
            (v is Quiet || v is Incomplete) ==> final(self).ledger().history()==old(self).ledger().history(),
            !(op is Raw) ==> !(v is Header),
            !(v is Header) ==> final(self).ledger().fine()==old(self).ledger().fine(),
            v is Header ==> ({
                let f=final(self).ledger().fine().last();let k=v->Header_0;
                &&& at.0<final(self).lanes().len() && final(self).lanes()[at.0 as int].owner()==f.owner && final(self).lanes()[at.0 as int].generation()==at.1
                &&& final(self).ledger().fine().len()==old(self).ledger().fine().len()+1
                &&& match k{
                    confined_boundary::stream::Step::Progress(n) if n>0=>{
                        let l=final(self).lanes()[at.0 as int];let h=l.active().unwrap().ticket().head();
                        &&& l.valid() && l.active().is_some() && n<=h.done()
                        &&& f.returned.accepted==h.wire().subrange(h.done() as int-n as int,h.done() as int)
                    },
                    _=>f.returned.accepted.len()==0,
                }
            }),
