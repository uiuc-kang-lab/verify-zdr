"""Stage the physical response authentication proof and its negative control."""
from pathlib import Path
from shutil import copyfile

HERE=Path(__file__).resolve().parent


def stage(dest):
    for name in ("worker_open_window.rs","worker_open_table.rs","worker_peer_window.rs",
                 "peer_cutoff_window.rs","peer_cutoff_table.rs"):
        copyfile(HERE/name,dest/name)


def control(lib,flags,reject):
    reject(lib,flags,lib.parent/"worker_open_window.rs","observed",
           (("valid && n==7557","valid && n==7556"),),
           module="retired_epoch::checkpoint::birth::altstack::transport::open")
    reject(lib,flags,lib.parent/"worker_peer_window.rs","observed",
           (("12_430_566_128nat","12_430_566_129nat"),),
           module="retired_epoch::checkpoint::birth::altstack::transport::open::peer")
    reject(lib,flags,lib.parent/"peer_cutoff_window.rs","observed",
           (("12_430_574_765nat","12_430_574_766nat"),),
           module="retired_epoch::checkpoint::birth::altstack::transport::open::peer::cutoff")
