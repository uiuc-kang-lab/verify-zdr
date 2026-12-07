import os
from pathlib import Path
import unittest


@unittest.skipUnless(all(os.getenv(key) for key in ("V3_BOOTSTRAP_CLIENT","V3_WORKER_BZIMAGE","V3_SERVICE_ELF")),
                     "set the enrolled client, worker kernel and service ELF for the live cutoff replay")
class PeerPublicationCutoff(unittest.TestCase):
    def test_original_creator_and_observer(self):
        from check_peer_publication_cutoff import check
        phases = check(*(Path(os.environ[key]) for key in ("V3_BOOTSTRAP_CLIENT","V3_WORKER_BZIMAGE","V3_SERVICE_ELF")))
        self.assertEqual([len(rows) for rows in phases.values()], [3360,6,392,4850])
