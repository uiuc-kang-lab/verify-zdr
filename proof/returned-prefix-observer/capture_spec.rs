        crate::ownership::ids(final(lanes)@)==crate::ownership::ids(old(lanes)@),
        // Additional result of the original Raw transition. Both sides describe
        // the same already-returned bytes in the old and new retained cursors.
        op is Raw ==> final(book).history()==old(book).history()
            && ((final(book).failure() matches Some(Failure::Finish(_))) ==
                (old(book).failure() matches Some(Failure::Finish(_))))
            && (out is Header || out is Quiet),
        !(op is Raw) ==> !(out is Header),
        !(out is Header) ==> final(book).fine()==old(book).fine(),
        out is Header ==> ({
            let step=out->Header_0;let data=final(book).fine().last().returned.accepted;
            match step{
                Step::Progress(n) if n>0=>{
                    let next=final(lanes)@[at.0 as int].active().unwrap().ticket().head();
                    &&& n<=next.done()
                    &&& data==next.wire().subrange(next.done() as int-n as int,next.done() as int)
                },
                _=>data.len()==0,
            }
        }),
