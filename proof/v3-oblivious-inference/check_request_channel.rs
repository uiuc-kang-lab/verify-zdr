// Run the verified reader on raw request ciphertexts from signed captures.
#[path="request_channel.rs"]
mod channel;
#[path="receipt_projection.rs"]
mod receipt_projection;
use channel::{bytes,PacketSource,Reader};
use vstd::prelude::*;

verus! {
struct Fixture<'a> {
    raw:Option<&'a [u8;1081]>, queried:bool, repeated:bool, count:Ghost<nat>,
}
impl<'a> PacketSource<'a> for Fixture<'a> {
    closed spec fn packet(&self)->Option<Seq<u8>> {bytes(self.raw)}
    closed spec fn calls(&self)->nat {self.count@}
    fn query(&mut self)->(out:Option<&'a [u8;1081]>) {
        self.repeated=self.queried;
        self.queried=true;
        self.count=Ghost(self.count@+1);
        self.raw
    }
}
impl<'a> Fixture<'a> {
    fn new(raw:Option<&'a [u8;1081]>)->(s:Self)
        ensures s.packet()==bytes(raw),s.calls()==0,
    {
        Fixture{raw,queried:false,repeated:false,count:Ghost(0)}
    }
}
}

fn exercise(raw:Option<&[u8;1081]>, presence:Option<bool>, capacities:&[usize]) {
    let mut fixture=Fixture::new(raw);
    let mut reader=Reader::new(presence);
    let mut frame=Vec::new();
    if let Some(body)=raw {
        frame.extend_from_slice(&(body.len() as u32).to_be_bytes());
        frame.extend_from_slice(body);
    }
    let mut position=0;
    let mut queried=false;
    for &capacity in capacities {
        let mut dest=vec![0xa5;capacity];
        let end=frame.len().min(position+capacity);
        let n=reader.read(&mut fixture,&mut dest);
        assert_eq!(n,end-position);
        assert_eq!(&dest[..n],&frame[position..end]);
        assert!(dest[n..].iter().all(|&b| b==0xa5));
        queried |= capacity>0 && (presence.is_none() || (presence==Some(true) && end>4));
        assert_eq!((fixture.queried,fixture.repeated),(queried,false));
        position=end;
    }
}

fn observed_returns(raw:Option<&[u8;1081]>, counts:&[usize]) {
    let mut fixture=Fixture::new(raw);
    let mut reader=Reader::new(None);
    let mut frame=Vec::new();
    if let Some(body)=raw {
        frame.extend_from_slice(&(body.len() as u32).to_be_bytes());
        frame.extend_from_slice(body);
    }
    let mut at=0;
    for &count in counts {
        let end=at+count;
        let mut buffer=vec![0xa5;count];
        reader.on_return(&mut fixture,&mut buffer);
        assert_eq!(buffer,&frame[at..end]);
        assert_eq!((fixture.queried,fixture.repeated),(end>4,false));
        at=end;
    }
}

fn tcp_returns(cipher:&[u8;1081]) {
    use std::io::{Read,Write};
    use std::net::{Shutdown,TcpListener,TcpStream};
    let listener=TcpListener::bind(("127.0.0.1",0)).unwrap();
    let mut sender=TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (mut receiver,_)=listener.accept().unwrap();
    let mut reader=Reader::new(None);
    let mut fixture=Fixture::new(Some(cipher));
    let mut at=0;
    let mut returns=Vec::new();
    for part in [&[0u8][..], &[0,4,57], &cipher[..1], &cipher[1..]] {
        sender.write_all(part).unwrap();
        let boundary=at+part.len();
        while at<boundary {
            let mut received=[0u8;128];
            let mut replay=[0u8;128];
            let n=receiver.read(&mut received).unwrap();
            assert!(n>0);
            reader.on_return(&mut fixture,&mut replay[..n]);
            assert_eq!(&replay[..n],&received[..n]);
            at+=n;
            assert_eq!((fixture.queried,fixture.repeated),(at>4,false));
            returns.push(n);
        }
    }
    sender.shutdown(Shutdown::Write).unwrap();
    assert_eq!(receiver.read(&mut [0u8;1]).unwrap(),0);
    reader.on_return(&mut fixture,&mut []);
    assert_eq!(at,1085);
    assert!(!fixture.repeated);
    println!("TCP request return counts {returns:?}");
}

fn main() {
    let mut paths=std::env::args_os().skip(1).peekable();
    assert!(paths.peek().is_some());
    for path in paths {
        let cipher:[u8;1081]=std::fs::read(path).unwrap().try_into().unwrap();
        tcp_returns(&cipher);
        for cut in 0..=1085 {
            observed_returns(Some(&cipher),&[0,cut,0,1085-cut,0]);
        }
        observed_returns(Some(&cipher),&[1;1085]);
        for presence in [None,Some(true)] {
            for cut in 0..=1085 {
                // Check the stopped view and then continue the same reader.
                exercise(Some(&cipher),presence,&[cut,0,1086,1]);
            }
            exercise(Some(&cipher),presence,&[1;1086]);
        }
    }
    observed_returns(None,&[0,0]);
    for presence in [None,Some(false)] {
        exercise(None,presence,&[0,0,4,0,1,1086]);
    }
    println!("verified stopped requests, public return counts, one-query budgets and absent packets");
}
