//! Abstract I/O labels on the original paired sockets during request transfer.
use super::Route;
use confined_boundary::effects::{Call,Io};
use vstd::prelude::*;
verus! {
pub enum Cause {BeforeIo,WriteReturnedFalse,FlushReturnedFalse,ShortRead,DifferentFrame,Complete}
pub open spec fn cause<I:Io,J:Io>(s:Route<I,J>,t:Route<I,J>)->Cause {
    let (c,j)=s.sockets();let(d,k)=t.sockets();
    let sent=d.log().skip(c.log().len() as int);let read=k.log().skip(j.log().len() as int);
    if sent.len()==0 {Cause::BeforeIo} else if sent.len()==1{Cause::WriteReturnedFalse}
    else if read.len()==0{Cause::FlushReturnedFalse} else if matches!(read.last(),Call::Read(_,_,false)){Cause::ShortRead}
    else if k.received().skip(j.received().len() as int)!=s.wire(){Cause::DifferentFrame}else{Cause::Complete}
}
pub open spec fn trace<I:Io,J:Io>(s:Route<I,J>,t:Route<I,J>)->bool {
    let (c,j)=s.sockets();let(d,k)=t.sockets();let frame=s.wire();
    let sent=d.observed().skip(c.observed().len() as int);let seen=k.received().skip(j.received().len() as int);
    let wrote=c.log().push(Call::Write(frame,frame,true));
    &&& d.received()==c.received() && k.observed()==j.observed()
    &&& d.observed()==c.observed()+sent && k.received()==j.received()+seen
    &&& sent.len()<=frame.len() && sent==frame.take(sent.len() as int) && seen.len()<=frame.len()
    &&& match cause(s,t) {
        Cause::BeforeIo=> d==c && k==j,
        Cause::WriteReturnedFalse=>d.log()==c.log().push(Call::Write(frame,sent,false)) && k==j,
        Cause::FlushReturnedFalse=> sent==frame && d.log()==wrote.push(Call::Flush(false)) && k==j,
        Cause::ShortRead=>sent==frame && d.log()==wrote.push(Call::Flush(true))
            && seen.len()<frame.len() && k.log()==j.log().push(Call::Read(frame.len(),seen,false)),
        Cause::DifferentFrame|Cause::Complete=>sent==frame && d.log()==wrote.push(Call::Flush(true))
            && seen.len()==frame.len() && k.log()==j.log().push(Call::Read(frame.len(),seen,true))
            && ((cause(s,t) is Complete)==(seen==frame)),
    }
}
}
