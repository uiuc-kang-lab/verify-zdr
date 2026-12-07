// Text transport for the strictly checked public Document. All strings emitted
// here are fixed vocabulary or lowercase hexadecimal encodings of octets.
use recorded_setup_export::{
    multi_context::Request, packet_environment::arguments::Arguments, public_context::Offered,
    recorded_setup_export::{Attempt,Document,Packet},
};

fn hex(bytes:&[u8])->String{
    const DIGITS:&[u8;16]=b"0123456789abcdef";
    let mut out=String::from("\"");
    for b in bytes{out.push(DIGITS[(b>>4) as usize] as char);out.push(DIGITS[(b&15) as usize] as char);}
    out.push('"');out
}
fn array<T>(items:&[T],render:impl Fn(&T)->String)->String{
    format!("[{}]",items.iter().map(render).collect::<Vec<_>>().join(","))
}
fn digests(d:&[[u8;32];4])->String{array(d,|b|hex(b))}
fn request(r:&Request)->String{
    format!(r#"{{"challenge":{},"deployment":{},"request":{},"response":{}}}"#,
        hex(&r.challenge),digests(&r.deployment),r.request,r.response)
}
fn offer(o:&Offered)->String{
    let c=&o.claim;
    format!(r#"{{"claim":{{"context":{},"challenge":{},"key":{},"deployment":{},"request":{},"response":{},"binding":{}}},"bytes":{}}}"#,
        c.context,hex(&c.challenge),hex(&c.key),digests(&c.deployment),c.request,c.response,hex(&c.binding),hex(&o.bytes))
}
fn args(a:&Arguments)->String{
    match a{
        Arguments::Unit=>r#"["unit"]"#.to_owned(),
        Arguments::Prologue(p,c,o)=>format!(r#"["prologue",{},{},{}]"#,hex(p),hex(c),hex(o)),
        Arguments::Peer(k,b)=>format!(r#"["peer",{},{}]"#,hex(k),hex(b)),
        Arguments::Send(b,original,n)=>format!(r#"["send",{},{},{}]"#,hex(b),original,n),
        Arguments::Receive(n,b)=>format!(r#"["receive",{},{}]"#,n,hex(b)),
    }
}
fn packet(p:&Packet)->String{
    format!(r#"{{"call":{:?},"address":{:?},"args":{},"reply":{}}}"#,
        p.call,p.address,args(&p.args),p.reply.as_ref().map_or_else(||"null".to_owned(),|b|hex(b)))
}
fn attempt(a:&Attempt)->String{
    let os=array(&a.orders,|o|format!("[{:?},{:?}]",o.0,o.1));
    format!(r#"{{"request":{},"result":{},"offer":{},"orders":{},"packets":{}}}"#,
        request(&a.request),a.result,a.offer.as_ref().map_or_else(||"null".to_owned(),offer),os,array(&a.packets,packet))
}
pub fn row(d:&Document,weight:u64)->String{
    let end=match d.end{0=>"Limit",1=>"Policy",2=>"Terminal",_=>panic!("invalid exported end")};
    format!(r#"{{"attempts":{},"end":"{}","history":{},"handoff":{},"weight":{}}}"#,
        array(&d.attempts,attempt),end,array(&d.history,|b|hex(b)),d.handoff,weight)
}
