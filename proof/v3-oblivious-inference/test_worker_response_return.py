import os
from pathlib import Path
import unittest


@unittest.skipUnless(os.getenv("V3_BOOTSTRAP_CLIENT"),"set the enrolled V3_BOOTSTRAP_CLIENT in the native-proof environment")
class WorkerResponseReturn(unittest.TestCase):
    def test_worker_and_constructor(self):
        from check_worker_response_return import check
        rows,calls=check(Path(os.environ["V3_BOOTSTRAP_CLIENT"]))
        self.assertEqual((len(rows),len(calls)),(6153,6))

    def test_complete_ordinary_classes(self):
        from check_worker_response_runtime import check
        schedules=check(Path(os.environ["V3_BOOTSTRAP_CLIENT"]))
        from check_worker_response_table import check as check_table
        check_table(schedules)
        changed = dict(schedules)
        changed["miss"] = [schedules["miss"][1], *schedules["miss"][1:]]
        with self.assertRaises(ValueError):
            check_table(changed)
        self.assertEqual([len(schedules[name]) for name in ("miss","match")],[6935,6949])

    @unittest.skipUnless(os.getenv("V3_WORKER_BZIMAGE"),"set V3_WORKER_BZIMAGE to the enrolled compressed kernel")
    def test_same_state_publication(self):
        from check_worker_response_publish import check
        check(Path(os.environ["V3_BOOTSTRAP_CLIENT"]),Path(os.environ["V3_WORKER_BZIMAGE"]))

    @unittest.skipUnless(os.getenv("V3_WORKER_BZIMAGE"),"set V3_WORKER_BZIMAGE to the enrolled compressed kernel")
    def test_live_worker_coordinator_and_dispatch(self):
        from check_worker_response_join import check
        check(Path(os.environ["V3_BOOTSTRAP_CLIENT"]),Path(os.environ["V3_WORKER_BZIMAGE"]))
