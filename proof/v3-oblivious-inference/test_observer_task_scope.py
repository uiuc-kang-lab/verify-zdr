import json
from collections import Counter
from pathlib import Path
import tarfile
import unittest

from check_observer_task_scope import catalog


class ObserverTaskScope(unittest.TestCase):
    def test_balanced_genuine_epoch(self):
        fixture = Path(__file__).with_name("framed-recipient-fixture")/"standalone-loopback-v5"/"evidence.tar.gz"
        with tarfile.open(fixture) as archive:
            def enrolled(file,key):
                return json.load(archive.extractfile("observer/session/"+file))[key]
            rows = {int(member.name.rsplit(".",1)[1]):archive.extractfile(member).read().decode().splitlines()
                    for member in archive.getmembers() if member.name.startswith("observer/checkpoint.timer.")}
            parent = enrolled("notification-reader.json","pid")
            client = enrolled("candidate-enrollment.json","pid")
            recipient = enrolled("summary.json","genuine_frame_decoder")["pid"]
        checked = catalog(rows,parent,client,recipient)
        self.assertEqual(Counter(role for role,_ in checked.values()),{"adapter":6,"client":3,"recipient":1})
        child = next(tid for tid,(role,birth) in checked.items() if role=="client" and tid!=client)
        with self.assertRaisesRegex(ValueError,"inventory"):
            catalog({tid:data for tid,data in rows.items() if tid!=child},parent,client,recipient)
        with self.assertRaisesRegex(ValueError,"lifetime"):
            catalog({**rows,parent:rows[parent]+[f"vfork() = {recipient}"]},parent,client,recipient)
        with self.assertRaisesRegex(ValueError,"enrolled role"):
            catalog({**rows,client:rows[client]+["fork() = 9999"],9999:[]},parent,client,recipient)
