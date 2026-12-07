"""Run the inline-buffer client and service codecs on the worker's request and response."""
import argparse
import ctypes
from hashlib import sha256
from pathlib import Path
from struct import pack_into

from check_public_fixture_input import fixture
from check_service_response_wire import BUFFER,PTR,SIZE,OptionSize,transcript,vector
from check_service_model_body import evaluate,sample
from check_stack_response_wire import Image,PIN,replay,require
from check_worker_provider_fixture import Provider
from stack_framed_session import FramedSession


class Exchange:
    def __init__(self,image,service,arm,select=None,eligible=True):
        self.provider=Provider(image)
        self.admitted,self.payload,_,_=self.provider.prepare(fixture(arm))
        require(self.admitted==(arm==0),"different prepared request admission")
        self.expected_ready=self.admitted and eligible
        self.select=select
        self.service=service
        self.outgoing,self.incoming=transcript()[-2:]
        self.channel=BUFFER(304)
        self.cipher=BUFFER(32)
        self.channel[:64]=self.outgoing+self.incoming
        require([image.relative[0xea5098+i] for i in (32,40,48)]==[0xd14160,0xd144d0,0xd14180],
                "different enrolled cipher vtable")
        pack_into("<QQ",self.channel,0xb0,ctypes.addressof(self.cipher),self.provider.base+0xea5098)
        pack_into("<II",self.channel,0x128,1052,16)
        abi=(PTR,PTR,ctypes.c_uint32,PTR,SIZE,PTR,SIZE,PTR,SIZE)
        self.image=image
        self.initial_channel=BUFFER(self.channel.raw,len(self.channel))
        self.framed=FramedSession(image,self.provider,self.channel)
        self.seal=ctypes.CFUNCTYPE(ctypes.c_ubyte,*abi)(self.provider.base+0xa7a650)
        self.open=ctypes.CFUNCTYPE(OptionSize,*abi)(self.provider.base+0xa7a480)

    def send(self,identity,payload):
        require(payload==self.payload,"different prepared request at caller")
        self.identity=identity
        body=bytes([1])+identity+payload
        scratch,wire=BUFFER(1065),BUFFER(1085)
        require(self.seal(self.channel,bytes(1),1052,body,len(body),scratch,1065,wire,1085)==1 and
                not any(scratch.raw),"candidate request seal failed")
        self.frame=wire.raw
        require(wire.raw[4:]==self.provider.encrypt(self.outgoing,len(body).to_bytes(4,"big")+body),
                "wrong candidate request representation")
        require(self.framed.send(identity,payload)==self.frame,"framed sender and record codec disagree")
        return self.frame

    def receive(self):
        key,expected,wire=vector(self.service,self.admitted,self.identity,request_wire=self.frame,select=self.select)
        require(key==self.incoming,"wrong service response direction")
        scratch,body=BUFFER(30),BUFFER(26)
        corrupt=wire[:-1]+bytes([wire[-1]^1])
        fork=BUFFER(self.channel.raw,len(self.channel))
        rejected=self.open(fork,bytes([1])+self.identity,16,corrupt,50,scratch,30,body,26)
        require(rejected.present==0 and not any(scratch.raw),"modified tag accepted or scratch retained")
        opened=self.open(self.channel,bytes([1])+self.identity,16,wire,50,scratch,30,body,26)
        require((opened.present,opened.value)==(1,26) and not any(scratch.raw) and body.raw==expected,
                "candidate failed to authenticate service response")
        result,delivered=self.framed.receive(wire)
        require(result[:2]==bytes([3,0]) and int.from_bytes(result[8:],"little")==26 and delivered==body.raw,
                "framed reader and record codec disagree")
        self.framed.require_bytes((32).to_bytes(4,"big")+self.provider.receipt(wire[4:]))
        self.framed.require_quiet()
        rejected_session=FramedSession(self.image,self.provider,self.initial_channel)
        try:
            require(rejected_session.send(self.identity,self.payload)==self.frame,"different negative request")
            rejected,cleared=rejected_session.receive(corrupt)
            require(rejected[0]!=3 and not any(cleared),"altered framed response delivered")
            rejected_session.require_quiet()
        finally:
            rejected_session.close()
        return wire,delivered


def check(client,service,model=None,arm=None):
    image=Image(client)
    require(sha256(image.data).hexdigest()==PIN,"different stack-buffer client")
    reference=None
    for case in ((0,1) if arm is None else (arm,)):
        computed={}
        for eligible in ((True,False) if model else (True,)):
            def select(base,payload):
                if payload not in computed:
                    accepted,body=evaluate(base,model,payload)
                    require(accepted==(case==0),"different enrolled model admission")
                    computed[payload]=body
                selected,_=sample(base,computed[payload],eligible)
                return selected
            peer=Exchange(image,service,case,select if model else None,eligible)
            try:
                rows,frees=replay(image,16,peer=peer)
            finally:
                peer.framed.close()
            require(len(rows)==6484 and len(frees)==4,"different caller trace length")
            require(reference is None or rows==reference,"different private caller PCs or addresses")
            reference=rows
            print("admitted" if peer.admitted else "refused","ready" if eligible else "miss",len(rows),flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("client","service"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--model",type=Path)
    cli.add_argument("--arm",choices=("admitted","refused"))
    args=cli.parse_args()
    check(args.client,args.service,args.model,None if args.arm is None else int(args.arm=="refused"))
