use vstd::prelude::*;
use alloc::vec::Vec;
use crate::observer::{Local,Route,Notice,Event,empty,route,change,recover};
verus! {
pub enum Input {
    Commit(Route,Vec<u8>), Issue(Route,usize), Read(Route,usize), Shut(Route), Eof(Route)
}
impl Input {
    pub open spec fn notice(&self)->Notice {match self {
        Self::Commit(r,b)=>Notice::Commit(*r,b@), Self::Issue(r,n)=>Notice::Issue(*r,*n as nat),
        Self::Read(r,n)=>Notice::Read(*r,*n as nat), Self::Shut(r)=>Notice::Shut(*r), Self::Eof(r)=>Notice::Eof(*r)
    }}
    fn address(&self)->(r:Route) ensures r==route(self.notice()) {match self {
        Self::Commit(r,_)|Self::Issue(r,_)|Self::Read(r,_)|Self::Shut(r)|Self::Eof(r)=>*r
    }}
}
pub enum Result { Foreign, Invalid, Acknowledged, Data(Vec<u8>) }
pub struct Reader { route:Route, sent:Vec<u8>, used:usize, pending:usize, shut:bool, eof:bool }
impl Reader {
    pub closed spec fn address(&self)->Route {self.route}
    pub closed spec fn view(&self)->Local {
        Local{sent:self.sent@,used:self.used as nat,pending:self.pending as nat,shut:self.shut,end:self.eof}
    }
    pub fn new(r:Route)->(reader:Self) ensures reader.address()==r,reader.view()==empty() {
        Self{route:r,sent:Vec::new(),used:0,pending:0,shut:false,eof:false}
    }
    pub fn apply(&mut self,input:&Input)->(out:Result)
        requires old(self).view().used<=old(self).view().sent.len(),
            (match input.notice() { Notice::Commit(s,b) if s==old(self).address()=>
                old(self).view().sent.len()+b.len()<=usize::MAX, _=>true }),
        ensures final(self).view().used<=final(self).view().sent.len(),final(self).address()==old(self).address(),
            ({let before=old(self).view();let n=input.notice();let same=route(n)==old(self).address();
              let found=recover(before,n);
              &&& match out {
                Result::Foreign=>!same && final(self).view()==before,
                Result::Invalid=>same && found.is_none() && final(self).view()==before,
                Result::Acknowledged=>same && found.is_some() && !(n is Read) &&
                    final(self).view()==change(before,route(n),n),
                Result::Data(b)=>same && found==Some(Event::Read(route(n),b@)) &&
                    final(self).view()==change(before,route(n),n)
              }
            })
    {
        let address=input.address();
        if self.route.id!=address.id || self.route.to_service!=address.to_service {return Result::Foreign;}
        match input {
            Input::Commit(_,v)=>{
                if self.shut || v.is_empty(){return Result::Invalid;}
                let ghost oldbytes=self.sent@;
                self.sent.extend_from_slice(v.as_slice());
                assert(self.sent@ =~= oldbytes+v@);
            },
            Input::Issue(_,n)=>{
                if self.eof || self.pending!=0 || *n==0{return Result::Invalid;}
                self.pending=*n;
            },
            Input::Read(_,n)=>{
                if *n==0 || *n>self.pending || *n>self.sent.len()-self.used{return Result::Invalid;}
                let start=self.used;
                let end=start+*n;
                let data=&self.sent[start..end];
                let mut result=Vec::new();
                result.extend_from_slice(data);
                assert(result@ =~= self.sent@.subrange(start as int,end as int));
                self.used=end;self.pending=0;
                return Result::Data(result)
            },
            Input::Shut(_)=>{
                if self.shut{return Result::Invalid;}
                self.shut=true;
            },
            Input::Eof(_)=>{
                if !self.shut || self.eof || self.pending==0 || self.used!=self.sent.len(){return Result::Invalid;}
                self.eof=true;self.pending=0;
            }
        }
        Result::Acknowledged
    }
}
}
