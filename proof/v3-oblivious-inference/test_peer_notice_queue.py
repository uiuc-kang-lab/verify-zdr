import os
from pathlib import Path
import unittest


ENV = ("V3_BOOTSTRAP_CLIENT","V3_WORKER_BZIMAGE","V3_SERVICE_ELF","V3_ACK_ORIGIN")


@unittest.skipUnless(all(os.getenv(key) for key in ENV), "set enrolled client, kernel, service and origin")
class PeerNoticeQueue(unittest.TestCase):
    def test_kernel_queue_and_competing_consumer(self):
        from check_peer_notice_queue import check
        check(*(Path(os.environ[key]) for key in ENV))
