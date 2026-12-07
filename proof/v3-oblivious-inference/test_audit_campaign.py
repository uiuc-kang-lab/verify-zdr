from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

from audit_campaign import attempt_id, evaluate, initialize, reserve


HERE = Path(__file__).resolve().parent


class CampaignTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.directory = self.root/"campaign"
        arm = dict(planned=3, alpha="1/40")
        self.plan = dict(histories=[[]], left=arm, right=arm)
        initialize(self.directory, self.plan)

    def test_prefix_only_witness_and_lost_slot(self):
        campaign = self.root / "prefix-campaign"
        arm = dict(planned=3, alpha="1/40")
        rounds = [dict(signal=[], public=dict(observation="offer", tick=3), private=[])]
        initialize(campaign, dict(cut=1, prefixes=[dict(rounds=rounds, continuation_overlap="1/2")],
                                  left=arm, right=arm))
        evidence = {}
        for role in ("genuine", "cover"):
            key = reserve(campaign, role, self.root / role)
            evidence[key] = dict(prefix=rounds)
        reserve(campaign, "cover", self.root / "lost")
        result = evaluate(campaign, evidence)
        from fractions import Fraction
        self.assertEqual(result["right"]["reserved_slots"], 2)
        self.assertEqual(result["right"]["attempts_upper"], 3)
        floor = Fraction(result["left"]["mass_floors"][0])
        self.assertGreater(floor, 0)
        self.assertEqual(Fraction(result["advantage_confidence_upper"]), 1-floor/2)

    def test_competing_launchers(self):
        def claim(i):
            try:
                return reserve(self.directory, "genuine", self.root/str(i))
            except ValueError as exc:
                self.assertIn("exhausted", str(exc))
        with ThreadPoolExecutor(max_workers=10) as pool:
            attempts = [v for v in pool.map(claim, range(20)) if v is not None]
        self.assertEqual(sorted(v.split("/")[-1] for v in attempts), ["1","2","3"])
        right = reserve(self.directory,"cover",self.root/"other")
        evidence = {key: [] for key in [*attempts,right]}
        scored = evaluate(self.directory,evidence)
        self.assertEqual(scored["left"]["hits"],[3])
        self.assertEqual(scored["right"]["hits"],[1])
        self.assertEqual(scored["right"]["attempts_upper"],3)
        self.assertEqual(scored["right"]["reserved_slots"],1)

    def test_simultaneous_capture_processes(self):
        def launch(i):
            command = [sys.executable,"-B",str(HERE/"capture_mailbox_real.py"),"1",str(self.root/f"run-{i}"),
                       str(self.root/"missing-client"),"unused","--preloaded-role","genuine",
                       "--campaign",str(self.directory)]
            run = subprocess.run(command,capture_output=True,text=True)
            self.assertNotEqual(run.returncode,0)
            return run.stderr.splitlines()[-1]
        with ThreadPoolExecutor(max_workers=8) as pool:
            outcomes = list(pool.map(launch, range(8)))
        self.assertEqual(sum("missing-client" in error for error in outcomes),3)
        self.assertEqual(outcomes.count("ValueError: left launch budget exhausted"),5)
        self.assertEqual(evaluate(self.directory,{})["left"]["reserved_slots"],3)

    def test_candidate_launch_reserves_before_preflight_and_replay_checks_its_origin(self):
        from canonical_candidate_profile import SPECIALIZED_WORKER, PUBLIC_LIFETIME
        from canonical_candidate_replay import replay_pair
        genuine, cover = self.root/"genuine", self.root/"cover"
        for role, folder in (("genuine", genuine), ("cover", cover)):
            command = [sys.executable, "-B", str(HERE/"session.py"), "launch",
                       "--canonical-candidate-role", role, "--candidate-profile", SPECIALIZED_WORKER,
                       "--campaign", str(self.directory), "unused", str(self.root/"missing-client"), str(folder)]
            run = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("missing-client", run.stderr)
            self.assertFalse(folder.exists())
            self.assertEqual(attempt_id(self.directory, folder, candidate_role=role, candidate_profile=SPECIALIZED_WORKER),
                             attempt_id(self.directory, folder))
        for left, right, profile in ((cover, genuine, SPECIALIZED_WORKER), (genuine, cover, PUBLIC_LIFETIME),
                                     (genuine, cover, SPECIALIZED_WORKER)):
            with self.assertRaisesRegex(ValueError, "campaign"):
                replay_pair(None, None, None, None, left, right, campaign=self.directory, candidate_profile=profile)
        result = evaluate(self.directory, {})
        for side in ("left", "right"):
            self.assertEqual(result[side]["reserved_slots"], 1)
            self.assertEqual(result[side]["attempts_upper"], 3)
            self.assertEqual(result[side]["retained"], 0)
        self.assertEqual(result["advantage_confidence_upper"], "1")

    def test_candidate_completion_binds_the_original_outputs_once(self):
        from audit_campaign import complete_candidate
        from canonical_candidate_profile import SPECIALIZED_WORKER
        folder = self.root/"capture"
        key = reserve(self.directory, "cover", folder, candidate_profile=SPECIALIZED_WORKER)
        (folder/"session").mkdir(parents=True)
        files = [folder/"result.json", folder/"session/summary.json", folder/"session/public-frames.bin"]
        for path in files:
            path.write_bytes(b"fixture")
        def lookup():
            return attempt_id(self.directory, folder, candidate_role="cover",
                              candidate_profile=SPECIALIZED_WORKER, require_completion=True)
        with self.assertRaisesRegex(ValueError, "completion"):
            lookup()
        with self.assertRaisesRegex(ValueError, "reservation"):
            complete_candidate(self.directory, folder, key+"0")
        complete_candidate(self.directory, folder, key)
        self.assertEqual(lookup(), key)
        with self.assertRaisesRegex(ValueError, "reservation"):
            complete_candidate(self.directory, folder, key)
        for path in files:
            path.write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "completion"):
                lookup()
            path.write_bytes(b"fixture")

    def test_candidate_reservation_rejects_old_capture_and_untagged_attempt(self):
        from canonical_candidate_profile import SPECIALIZED_WORKER
        old = self.root/"existing"
        old.mkdir()
        with self.assertRaisesRegex(ValueError, "fresh output path"):
            reserve(self.directory, "cover", old, candidate_profile=SPECIALIZED_WORKER)
        self.assertEqual(evaluate(self.directory, {})["right"]["reserved_slots"], 0)
        legacy = self.root/"legacy"
        reserve(self.directory, "genuine", legacy)
        with self.assertRaisesRegex(ValueError, "missing candidate"):
            attempt_id(self.directory, legacy, candidate_role="genuine", candidate_profile=SPECIALIZED_WORKER)

    def test_failed_and_interrupted_launches_spend_slots(self):
        command = [sys.executable,"-B",str(HERE/"capture_mailbox_real.py"),"1",str(self.root/"failed"),
                   str(self.root/"absent-client"),str(self.root/"absent-policy"),"--preloaded-role","cover",
                   "--campaign",str(self.directory)]
        run = subprocess.run(command,capture_output=True,text=True)
        self.assertNotEqual(run.returncode,0)
        self.assertIn("absent-client",run.stderr)
        self.assertFalse((self.root/"failed").exists())
        self.assertTrue(attempt_id(self.directory,self.root/"failed").endswith("/right/1"))
        script = ('import os, sys; from pathlib import Path; from audit_campaign import reserve; '
                  'reserve(Path(sys.argv[1]),"cover",Path(sys.argv[2])); os._exit(27)')
        run = subprocess.run([sys.executable,"-B","-c",script,str(self.directory),str(self.root/"crashed")],cwd=HERE)
        self.assertEqual(run.returncode,27)
        self.assertTrue(reserve(self.directory,"cover",self.root/"third").endswith("/right/3"))
        run = subprocess.run(command,capture_output=True,text=True)
        self.assertIn("budget exhausted",run.stderr)
        scored = evaluate(self.directory,{})
        self.assertEqual(scored["advantage_confidence_upper"],"1")
        self.assertEqual(scored["right"]["retained"],0)
        self.assertEqual(scored["right"]["reserved_slots"],3)

    def test_reuse_and_foreign_evidence(self):
        with self.assertRaises(FileExistsError):
            initialize(self.directory,self.plan)
        folder = self.root/"same"
        reserve(self.directory,"genuine",folder)
        with self.assertRaises(sqlite3.IntegrityError):
            reserve(self.directory,"cover",folder)
        other = self.root/"other-campaign"
        initialize(other,self.plan)
        foreign = reserve(other,"cover",folder)
        with self.assertRaisesRegex(ValueError,"different campaign"):
            evaluate(self.directory,{foreign: []})
        with self.assertRaisesRegex(ValueError,"explicit"):
            reserve(self.directory,None,self.root/"unknown")

    def test_partial_clock_record_scored_against_stored_group(self):
        group = self.root/"group"
        arm = dict(planned=1, alpha="1/40")
        band = dict(rounds=[dict(signal=[],public="checkpoint",private=[])], offsets=[0],first_tick=[1,5])
        initialize(group, dict(bands=[dict(band,tick_cap="1/4")],left=arm,right=arm))
        left = reserve(group,"genuine",self.root/"genuine")
        right = reserve(group,"cover",self.root/"cover")
        result = evaluate(group,{left:dict(possible_bands=[band]),
                                 right:dict(possible_bands=[dict(band,first_tick=[4,6])])})
        self.assertEqual(result["left"]["confirmed_hits"],1)
        self.assertEqual(result["right"]["confirmed_hits"],0)

    def test_ticket_claim_bound_to_registered_attempt(self):
        group = self.root/"tickets"
        arm = dict(planned=2,alpha="1/40")
        mapping = dict(width=2,rows=[dict(tickets=[0,2],first_tick=[4,6],offsets=[0],
                                          rounds=[dict(signal=[],public="release",private=[])])])
        initialize(group,dict(tickets=dict(left=mapping,right=mapping),left=arm,right=arm))
        a=reserve(group,"genuine",self.root/"g")
        b=reserve(group,"cover",self.root/"c")
        h=[dict(signal=[],public=dict(tick=4,observation="release"),private=[])]
        report=evaluate(group,{a:dict(ticket=0,history=h),b:dict(ticket=1,history=h)})
        self.assertEqual(report["left"]["confirmed_hits"],1)
        self.assertEqual(report["right"]["confirmed_hits"],0)
        self.assertEqual(report["advantage_confidence_upper"],"1")

    def test_prediction_campaign_counts_ticket_only_and_unused_slots(self):
        campaign = self.root/"prediction"
        h = [dict(signal=[],public=dict(tick=4,observation="release"),private=[])]
        meta = [dict(signal=[],public="release",private=[])]
        m = dict(width=8,rows=[dict(tickets=[0,4],first_tick=[4,5],offsets=[0],rounds=meta),
                               dict(tickets=[4,8],first_tick=[5,6],offsets=[0],rounds=meta)])
        a = dict(planned=3,alpha="1/80",check_alpha="1/80")
        initialize(campaign,dict(tickets=dict(left=m,right=m),predictions=dict(histories=[h]),left=a,right=a))
        chosen = reserve(campaign,"genuine",self.root/"chosen")
        other = reserve(campaign,"genuine",self.root/"other")
        result = evaluate(campaign,{chosen:dict(ticket=1),other:dict(ticket=6)})
        from prefix_distance import paired_upper
        from fractions import Fraction
        self.assertEqual(result["left"]["hits"],[1])
        self.assertEqual(Fraction(result["left"]["mismatch_upper"]),paired_upper(3,2,Fraction(1,80)))
        self.assertEqual(result["left"]["reserved_slots"],2)
