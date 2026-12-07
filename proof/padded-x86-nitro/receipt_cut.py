"""Withhold the final receipt byte between the client observer and the Nitro relay."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import socket


def read_exact(stream, size):
    data = bytearray()
    while len(data)<size:
        part = stream.recv(size-len(data))
        if not part:
            raise ValueError("EOF within frame at receipt-cut proxy")
        data.extend(part)
    return data


def forward(listener, port):
    peer,_ = listener.accept()
    with peer, socket.create_connection(("127.0.0.1",port),timeout=180) as relay:
        peer.settimeout(180)
        for i,width in enumerate((32,None,48,48,16421,61470,32)):
            source,dest = (peer,relay) if i%2==0 else (relay,peer)
            header = read_exact(source,4)
            size = int.from_bytes(header,"big")
            if (width is not None and size!=width) or not 0<size<=65536:
                raise ValueError("different frame at receipt-cut proxy")
            packet = header+read_exact(source,size)
            if i==6:
                relay.sendall(packet[:-1])
                relay.shutdown(socket.SHUT_WR)
            else:
                dest.sendall(packet)
        if relay.recv(1) or peer.recv(1):
            raise ValueError("unexpected trailing data at receipt-cut proxy")


@contextmanager
def proxy(port):
    with socket.socket() as listener, ThreadPoolExecutor(max_workers=1) as pool:
        listener.bind(("127.0.0.1",0))
        listener.listen(1)
        listener.settimeout(30)
        result = pool.submit(forward,listener,port)
        yield listener.getsockname()[1]
        result.result(timeout=190)
