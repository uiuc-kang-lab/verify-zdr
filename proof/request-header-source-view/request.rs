use vstd::prelude::*;
use confined_boundary::{composition::{self,Failure,Transport},effects::{self,Error},stream::Raw};
use crate::{cuts,writer::{self,Writer}};

verus! {
// Specializes the first application output after the actual ordinary seal.
// Preceding client validation/approval is a qualification condition.
pub fn send<S:Raw,T:Transport>(io:&mut Writer<S>,transport:&mut T,id:&[u8;8],body:&[u8],
    record:&mut[u8],cipher:&mut[u8],maximum:usize)->(r:Result<Result<(),Error>,Failure>)
    requires old(io).valid(),8<=body.len()<=61440,
    ensures final(io).valid(),old(io).log().is_prefix_of(final(io).log()),
        r is Err ==> final(io).log()==old(io).log() && final(io).observed()==old(io).observed(),
        r is Ok ==> {
            let n=body.len()+25;
            let wire=final(cipher)@.take(n);
            let local=final(io).log().skip(old(io).log().len() as int);
            &&& n<=final(cipher).len() && wire.len()==n
            &&& cuts::row(local,wire,old(io).observed().len())
            &&& effects::extension(old(io).observed(),final(io).observed(),effects::frame(wire))
        },
{
    let n=composition::send_request(transport,id,body,record,cipher,maximum)?;
    let ghost begin=io.log().len();
    let ghost base=io.observed().len();
    let bytes=&cipher[..n];
    let result=writer::framed_write(io,bytes,61440+26);
    proof {
        cuts::suffix(io.log(),old(io).log(),io.initial(),base,io.observed().len());
        let h=io.log().skip(begin as int);
        assert forall|j:int| 0<=j<h.len() implies #[trigger] writer::framing(bytes@,base,h[j]) by {
            assert(h[j]==io.log()[begin+j]);
        }
        assert(bytes@ =~= cipher@.take(n as int));
    }
    Ok(result)
}
}
