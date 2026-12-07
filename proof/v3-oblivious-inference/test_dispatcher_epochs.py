import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

import check_dispatcher_epochs as epochs
from relay_extent import BASE


class DispatcherEpochTests(unittest.TestCase):
    def test_release_samples_bind_to_first_observed_entry_and_successful_retry(self):
        import copy
        from dispatcher_trace import check_release_observations, release_observations
        from replay_wake_order import RESTART
        prefix = "clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, {tv_sec=2, tv_nsec=0}, "
        success = prefix+"NULL) = 0"
        retry = prefix+"NULL)"+RESTART
        raw = ["close(5) = 0",retry,"--- SIGUSR1 ---",success]
        observed = {}
        release_observations([raw[0],prefix],1_700_000_000,observed)
        release_observations(raw,2_000_300_000,observed)
        release_observations(raw,2_000_400_000,observed)
        def check(data):
            return check_release_observations(raw,data,2_000_000_000,2_001_000_000)
        self.assertEqual(check(observed),{"entry":1_700_000_000,"return":2_000_300_000})
        for key,field,value in (("entry","line",0),("entry","line",3),("return","line",1),("entry","target_ns",1),("entry","length",5),
                                ("return","length",len(prefix)),("entry","seen_ns",900_000_000),
                                ("return","seen_ns",1_999_999_999),("return","seen_ns",2_002_000_000)):
            altered = copy.deepcopy(observed)
            altered[key][field] = value
            with self.subTest(key=key,field=field), self.assertRaises(ValueError):
                check(altered)
        with self.assertRaises(ValueError):
            check({"entry":observed["entry"]})
        raw[1] = retry.replace("tv_sec=2","tv_sec=3")
        with self.assertRaises(ValueError):
            check(observed)

    def test_image_record_must_match_full_inspection(self):
        source = epochs.HERE/'dispatcher-genuine-absolute-wait-fixture'
        measured = epochs.load(epochs.HERE/'receiver-image-evidence.json')['image']
        summary = epochs.load(source/'summary.json')
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)/source.name
            folder.mkdir()
            (folder/'policy.json').symlink_to(source/'policy.json')
            with self.assertRaisesRegex(ValueError, 'missing per-session image'):
                epochs.check_epoch(folder, summary, measured, None, None, None)
            mutated = dict(measured, pcrs=dict(measured['pcrs'], PCR0='0'*96))
            (folder/'image-replay.json').write_text(json.dumps(mutated))
            with self.assertRaisesRegex(ValueError, 'different per-session image'):
                epochs.check_epoch(folder, summary, measured, None, None, None)

    def test_other_signed_module_rejected_by_launch_check(self):
        folder = epochs.HERE/'dispatcher-genuine-absolute-wait-fixture'
        summary = epochs.load(folder/'summary.json')
        evidence = epochs.load(epochs.HERE/'receiver-image-evidence.json')
        other = evidence['epochs']['cover']['signed_module']
        launch_key = runpy.run_path(str(BASE/'replay_session.py'))['modules'].launch_key
        # Supply the already-extracted signed identity of a different epoch.
        approval = json.dumps(epochs.load(folder/"replay.json")["approval"]).encode()
        with patch.object(epochs.subprocess,'check_output',return_value=approval), patch.object(
                epochs,'signed_module',return_value=other):
            with self.assertRaisesRegex(ValueError, 'signed module'):
                epochs.check_epoch(folder, summary, evidence['image'], None, None, (None, launch_key))


if __name__ == '__main__':
    unittest.main()
