"""Execute the candidate's two compiled framed calls with a private local stream."""
import ctypes
import socket
from select import select
from struct import pack_into

from check_service_response_wire import BUFFER,PTR,SIZE,require


class FramedSession:
    def __init__(self,image,provider,channel):
        self.base=provider.base
        self.channel=BUFFER(channel.raw,len(channel))
        self.pending=BUFFER(312)
        self.objects=[BUFFER(n) for n in (1,64,112,32)]
        self.releases=[]
        for index,(table,obj) in enumerate(zip((0xea4fc8,0xea4f68,0xea4fe8,0xea5098),self.objects)):
            pack_into("<QQ",self.channel,0x80+index*16,ctypes.addressof(obj),self.base+table)
        self.dealloc=ctypes.CFUNCTYPE(None,PTR,SIZE,SIZE)(
            lambda address,size,align:self.releases.append((address,size,align)))
        # The harness owns the ctypes buffers. The ELF executes their destructors.
        # Record the three nonzero allocation releases at the Rust ABI.
        require(image.relative[0xeac878]==0xa85680,"different candidate release slot")
        self.previous_dealloc=PTR.from_address(self.base+0xeac878).value
        PTR.from_address(self.base+0xeac878).value=ctypes.cast(self.dealloc,PTR).value
        self.send_call=ctypes.CFUNCTYPE(PTR,*([PTR]*12))(self.base+0xa7db10)
        self.read_call=ctypes.CFUNCTYPE(PTR,*([PTR]*9))(self.base+0xa7d510)
        self.left,self.right=socket.socketpair()
        self.right.settimeout(2)
        self.fd=ctypes.c_int(self.left.fileno())
        self.io=PTR(ctypes.addressof(self.fd))

    def send(self,identity,payload):
        original,scratch,wire=[BUFFER(n) for n in (1061,1065,1085)]
        self.send_call(self.pending,self.channel,ctypes.byref(self.io),identity,payload,len(payload),
                       original,1061,scratch,1065,wire,1085)
        self.require_bytes(wire.raw)
        require(self.pending.raw[0x12b]!=2 and not any(original.raw+scratch.raw),
                "framed sender rejected request or retained scratch")
        return wire.raw

    def require_bytes(self,expected):
        received=bytearray()
        while len(received)<len(expected):
            chunk=self.right.recv(len(expected)-len(received))
            require(chunk,"truncated client stream write")
            received.extend(chunk)
        require(received==expected,"different client stream write")

    def receive(self,wire):
        result,buffer,scratch,body=[BUFFER(n) for n in (16,50,30,26)]
        self.right.sendall(wire)
        self.read_call(result,self.pending,ctypes.byref(self.io),buffer,50,scratch,30,body,26)
        require(buffer.raw==wire and not any(scratch.raw),"framed reader changed wire or retained scratch")
        expected=[(ctypes.addressof(obj),size,align)
                  for obj,size,align in zip(self.objects[1:],(64,112,32),(1,8,1))]
        require(self.releases==expected,"different provider releases")
        return result.raw,body.raw

    def require_quiet(self):
        require(not select([self.right],[],[],0)[0],"unexpected client receipt")

    def close(self):
        PTR.from_address(self.base+0xeac878).value=self.previous_dealloc
        self.left.close()
        self.right.close()
