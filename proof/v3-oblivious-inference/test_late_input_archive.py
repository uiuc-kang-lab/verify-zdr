"""Replay archived opening evidence off-line without provisioning either guest."""
import copy
import json
import os
from pathlib import Path
import unittest

from host_group_lifecycle import audit, FORMAT
from late_input_pair import ARCHIVE, campaign_audit, opening, verify


VERIFIERS=("V3_PRIVATE_COMPLETION_OFFER_VERIFIER","V3_PRIVATE_COMPLETION_SERVICE_VERIFIER","V3_PRIVATE_COMPLETION_VERIFIER")


class Archive(unittest.TestCase):
    def test_retained_openings_and_attempts(self):
        report=json.loads((ARCHIVE/"verified.json").read_bytes())
        self.assertEqual(campaign_audit(ARCHIVE),report["attempts"])
        teardown=report["exit_roles_refused_minus_admitted"]["teardown_to_exit"]
        self.assertEqual(teardown["final_cleanup_cli_family"],[-4990135,-4990135])
        self.assertEqual(teardown["detached_caller"],[0,0])
        for arm in ("admitted","refused"):
            path=ARCHIVE/arm
            checked=opening(path, report["arms"][arm],exit_roles=True)
            self.assertEqual(checked,report["late_openings"][arm])
            self.assertGreater(checked["detached_before_opening"][0],0)
            self.assertGreater(checked["native_outer_before_opening"],0)
            self.assertEqual(checked["native_outer_opening_to_receipt_given_order"],[6426,6477])
            with self.assertRaises(ValueError):
                opening(path,report["arms"]["refused" if arm=="admitted" else "admitted"])
            witness=dict(format=FORMAT,trace=json.loads((path/"host-lifecycle.json").read_bytes()),
                         groups=json.loads((path/"task-groups.json").read_bytes()))
            bad=copy.deepcopy(witness)
            bad["groups"][0][-1]+=1
            with self.assertRaises(ValueError):
                audit(bad)

    @unittest.skipUnless(all(os.getenv(k) for k in VERIFIERS),"requires pinned signed receipt verifiers")
    def test_signed_replay(self):
        paths=[Path(os.environ[k]) for k in VERIFIERS]
        verify(ARCHIVE,*paths,native_outer=True)
