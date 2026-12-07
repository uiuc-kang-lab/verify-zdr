"""Preload the public pthread marker used for randomized qualification sweeps."""
import ctypes
import os
from pathlib import Path

IMAGE = Path(__file__).with_name("public-marker-x86_64.elf")
PIN = "b7748ac99035914e1d44a3639f7cfe7eccc0c55401ba19e5fc2fc5f17f16c679"
PROFILE = "joined-pthread-gettid-before-provision-v1"


def load():
    from mailbox_placement import sealed_image
    with sealed_image(IMAGE, 13152, PIN, "v3-public-marker") as fd:
        # Other sealed libraries use /proc/self/fd. A reused descriptor
        # number must not hit a different, previously loaded dlopen name.
        lib = ctypes.CDLL(f"/proc/thread-self/fd/{fd}", mode=os.RTLD_NOW)
    marker = lib.public_marker
    marker.argtypes = []
    marker.restype = ctypes.c_int
    return marker


def check_enrollment(host, required=False):
    if not required and "public_marker_profile" not in host and "public_marker_sha256" not in host:
        return
    if host.get("public_marker_profile") != PROFILE or host.get("public_marker_sha256") != PIN:
        raise ValueError("different public marker enrollment")
