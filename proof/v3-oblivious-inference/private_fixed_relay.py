"""Outer completion transport with one successful Python socket operation per wire byte."""

PROFILE="single-byte-ingress-v1"
NATIVE_PROFILE="native-single-byte-ingress-v1"


def read_exact(stream,width):
    data=bytearray(width)
    dest=memoryview(data)
    for i in range(width):
        if stream.recv_into(dest[i:i+1])!=1:
            raise ValueError("truncated fixed-byte ingress frame")
    return bytes(data)


def read_frame(stream,minimum,maximum):
    width=int.from_bytes(read_exact(stream,4),"big")
    if not minimum<=width<=maximum:
        raise ValueError("public frame outside its protocol bounds")
    return read_exact(stream,width)


def write_frame(stream,data):
    wire=memoryview(len(data).to_bytes(4,"big")+data)
    for i in range(len(wire)):
        if stream.send(wire[i:i+1])!=1:
            raise ValueError("incomplete fixed-byte ingress forward")


def read_frame_after_first(stream,minimum,maximum,mark):
    first=read_exact(stream,1)
    mark()
    width=int.from_bytes(first+read_exact(stream,3),"big")
    if not minimum<=width<=maximum:
        raise ValueError("public frame outside its protocol bounds")
    return read_exact(stream,width)


def write_request_with_last_cut(stream,data,mark):
    wire=memoryview(len(data).to_bytes(4,"big")+data)
    for i in range(len(wire)-1):
        if stream.send(wire[i:i+1])!=1:
            raise ValueError("incomplete fixed-byte ingress forward")
    mark()
    if stream.send(wire[-1:])!=1:
        raise ValueError("incomplete fixed-byte ingress forward")
