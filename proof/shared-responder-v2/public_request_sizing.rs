//! The only bytes retained by this policy are a complete, returned public request header.
use super::*;
use confined_boundary::offer;
use crate::causal_sizing::PublicSizing;

verus! {
pub type Past=(usize,Option<[u8;4]>);

pub open spec fn excluded(cipher:int)->bool {
    25<=cipher<=61465 && (cipher<33 || cipher>16417)
}
pub open spec fn choose_at(p:Past,socket:usize)->Option<u32>{
    if p.0==socket && (p.1 matches Some(h) && excluded(offer::word(h@,0))){Some(0u32)}else{None}
}
pub fn classify_public_request(header:&[u8])->(n:Option<u32>)
    ensures n==if header.len()==4 && excluded(offer::word(header@,0)){Some(0u32)}else{None},
{
    if header.len()!=4{return None;}
    let n=offer::read_word(header,0);
    if 25<=n && n<=61465 && (n<33 || n>16417){Some(0)}else{None}
}

pub struct HeaderSizing {
    socket:usize,
    header:Option<[u8;4]>,
    source:Ghost<Option<(Order,Log)>>,
}
impl HeaderSizing {
    pub closed spec fn history(&self)->Past{(self.socket,self.header)}
    pub closed spec fn source(&self)->Option<(Order,Log)>{self.source@}
    pub fn missing(socket:usize)->(p:Self)
        ensures p.history()==(socket,None),p.source().is_none(),
    {Self{socket,header:None,source:Ghost(None)}}

    pub open spec fn checked(&self)->bool{
        &&& self.history().1.is_some()==self.source().is_some()
        &&& self.source() matches Some((o,h)) ==> ({
            let w=self.history().1.unwrap();
            &&& o.valid() && o.socket()==self.history().0 && o.cut().is_prefix_of(h)
            &&& offer::word(w@,0)==o.ciphertext().len()
            &&& w@==offer::word_bytes(o.ciphertext().len() as u32)
        })
    }
}
impl PublicSizing for HeaderSizing {
    type Past=Past;
    open spec fn past(&self)->Past{self.history()}
    open spec fn rule()->spec_fn(Past,usize)->Option<u32>{|p:Past,s:usize| choose_at(p,s)}
    fn choose(&self,socket:usize)->(n:Option<u32>){
        if socket!=self.socket{return None;}
        match &self.header {Some(h)=>classify_public_request(h),None=>None}
    }
}
proof fn decode_word(n:u32) ensures offer::word(offer::word_bytes(n),0)==n {
    assert(n==((n>>24) as u8 as u32)*16777216u32+((n>>16) as u8 as u32)*65536u32+
                ((n>>8) as u8 as u32)*256u32+(n as u8 as u32)) by(bit_vector);
}

pub open spec fn request_start<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:Sessions<'p,C,G,R,H,P>,s:usize,
)->bool {
    s<app.seats().len() && (app.seats()[s as int].account() matches Account::Active(a)
        && a.request_write().part()==Part::Header && a.request_write().cursor()==0)
}

/// Execute the ordinarily scheduled transfer once. Only a complete first header
/// is eligible at this precision. Partial observations can remain Missing.
pub fn write<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>(
    app:&mut Sessions<'p,C,G,R,H,P>,socket:usize,n:usize,
)->(out:(Vec<u8>,HeaderSizing))
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),
        out.1.checked(),out.1.history().0==socket,
        out.1.history().1.is_some()==(request_start(*old(app),socket) && out.0.len()==4),
        out.1.history().1 matches Some(h) ==> h@==out.0@ &&
            out.1.source()==Some((old(app).seats()[socket as int].account()->Active_0.order(),old(app).log())),
        out.0.len()>0 ==> ({
            let w=old(app).seats()[socket as int].writer(Output::Request).unwrap();
            out.0.len()==n && out.0@==w.wire().subrange(w.cursor() as int,w.cursor()+n)
        }),
{
    let eligible=if socket>=app.seats.len(){false}else{
        match &app.seats[socket].account { Account::Active(w)=>w.request_write.starts_header(),_=>false }
    };
    let bytes=app.progress(socket,Output::Request,n);
    if !eligible || bytes.len()!=4{return (bytes,HeaderSizing::missing(socket));}
    let mut h=[0u8;4];h.copy_from_slice(bytes.as_slice());
    let ghost account=old(app).seats()[socket as int].account()->Active_0;
    let ghost o=account.order();
    proof {
        assert(old(app).seats()[socket as int].valid::<C>(old(app).log()));
        assert(account.valid::<C>());
        assert(h@ =~= bytes@);
        assert(h@ =~= offer::word_bytes(o.ciphertext().len() as u32));
        decode_word(o.ciphertext().len() as u32);
    }
    (bytes,HeaderSizing{socket,header:Some(h),source:Ghost(Some((o,old(app).log())))})
}

/// The provenance must belong to the same order and precede the actual
/// decision. That check is proof-only and never enters the policy's rule.
pub open spec fn before(p:HeaderSizing,o:Order,prefix:Log)->bool{
    p.checked() && (p.source() matches Some((observed,cut))
        && observed.socket()==o.socket() && observed.cut()==o.cut()
        && observed.ciphertext()==o.ciphertext() && cut.is_prefix_of(prefix))
}
}
