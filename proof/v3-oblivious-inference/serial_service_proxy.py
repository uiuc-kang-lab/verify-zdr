"""Forward the enrolled inner service protocol in its causal frame order."""
import errno
import socket

from private_fixed_relay import read_frame,write_frame

PROFILE="serial-service-frames-v1"
NATIVE_PROFILE="native-serial-service-frames-v1"
# Sizes exclude the 4-byte framing header. The service's attested offer and
# the caller challenge have already been exchanged when this function runs.
BODY_WIDTHS=(48,48,1081,46,32)


def complete(peer,service,read=read_frame,write=write_frame):
    for i,width in enumerate(BODY_WIDTHS):
        source,destination=(peer,service) if i%2==0 else (service,peer)
        body=read(source,width,width)
        write(destination,body)
    # The 32-byte receipt completes the public protocol in both directions.
    for stream in (service,peer):
        try:
            stream.shutdown(socket.SHUT_WR)
        except OSError as err:
            if err.errno!=errno.ENOTCONN:
                raise
    if peer.recv(1) or service.recv(1):
        raise ValueError("unexpected bytes after inner service receipt")
