"""Enrolled fixed-width native forwarding for the inner and outer socket relays."""
import ctypes
import fcntl
from hashlib import sha256
from functools import lru_cache
import math
import os
from pathlib import Path
import threading

from mailbox_placement import image_seals, sealed_image

from serial_service_proxy import NATIVE_PROFILE as PROFILE
IMAGE = Path(__file__).with_name("native-serial-bytes-x86_64.elf")
PIN = "ad5a554bae9b45bca92fd8f7f88a6dce6a7550eac15b56c5864bee050e883c3d"


@lru_cache(maxsize=1)
def loaded_image():
    with sealed_image(IMAGE, 12952, PIN, "v3-inner-bytes") as fd:
        library = ctypes.CDLL(f"/proc/self/task/{threading.get_native_id()}/fd/{fd}")
        fn = library.transfer
        address = ctypes.cast(fn, ctypes.c_void_p).value
        backing = os.fstat(fd)
        for line in Path("/proc/self/maps").read_text().splitlines():
            span, mode, file_offset, device, inode, *_ = line.split()
            begin, end = (int(n, 16) for n in span.split("-"))
            major, minor = (int(n, 16) for n in device.split(":"))
            if (begin <= address < end and mode == "r-xp" and int(inode) == backing.st_ino
                    and os.makedev(major, minor) == backing.st_dev):
                offset = address-begin+int(file_offset,16)
                if offset!=0x1000 or address+0xae>end:
                    raise ValueError("unexpected bounds for native transfer")
                code = ctypes.string_at(address,0xae)
                seals = fcntl.fcntl(fd,fcntl.F_GET_SEALS)
                if code!=os.pread(fd,0xae,offset) or seals!=image_seals():
                    raise ValueError("native transfer differs from its sealed text")
                break
        else:
            raise ValueError("transfer entry outside enrolled relay")
    fn.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int]
    fn.restype = ctypes.c_int
    return fn, dict(launcher_tid=threading.get_native_id(),elf_sha256=PIN,entry_offset=offset,
                    code_bytes=len(code),code_sha256=sha256(code).hexdigest(),mode=mode,seals=seals)


def load():
    return loaded_image()[0]


def enrollment():
    return loaded_image()[1].copy()


def check_enrollment(row,root_tid):
    code=IMAGE.read_bytes()
    expected=dict(launcher_tid=root_tid,elf_sha256=PIN,entry_offset=0x1000,code_bytes=0xae,
                  code_sha256=sha256(code[0x1000:0x10ae]).hexdigest(),mode="r-xp",seals=image_seals())
    if type(root_tid) is not int or root_tid<=0 or sha256(code).hexdigest()!=PIN or row!=expected:
        raise ValueError("different native outer launcher or mapped transfer")


def transfer(stream, buffer, writing):
    timeout = stream.gettimeout()
    if timeout is None or not 0 < timeout <= 2_147_483:
        raise ValueError("expected a finite positive service timeout")
    view = (ctypes.c_ubyte * len(buffer)).from_buffer(buffer)
    status = load()(stream.fileno(), view, len(view), writing, math.ceil(1000 * timeout))
    if status:
        raise OSError(-status, os.strerror(-status))


def read_frame_after_first(stream, minimum, maximum, mark):
    header = bytearray(4)
    transfer(stream, memoryview(header)[:1], False)
    mark()
    transfer(stream, memoryview(header)[1:], False)
    return read_body(stream, header, minimum, maximum)


def read_frame(stream, minimum, maximum):
    header = bytearray(4)
    transfer(stream, header, False)
    return read_body(stream, header, minimum, maximum)


def read_body(stream, header, minimum, maximum):
    width = int.from_bytes(header, "big")
    if not minimum <= width <= maximum:
        raise ValueError("public frame outside its protocol bounds")
    body = bytearray(width)
    transfer(stream, body, False)
    return body


def write_frame(stream, data):
    packet = bytearray(len(data).to_bytes(4, "big"))
    packet.extend(data)
    transfer(stream, packet, True)

def write_request_with_last_cut(stream, data, mark):
    packet = bytearray(len(data).to_bytes(4, "big"))
    packet.extend(data)
    wire = memoryview(packet)
    transfer(stream, wire[:-1], True)
    mark()
    transfer(stream, wire[-1:], True)
