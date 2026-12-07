import copy
import os
import sys
import unittest

import host_task_lifecycle as lifecycle
from host_birth_sweeps import comparison,cut,exchange,interval
from test_host_exchange_envelope import inputs


def add_synthetic_sweeps(record):
    """Assign interior values to archived lifetimes solely to test bound arithmetic."""
    record=copy.deepcopy(record)
    tree=lifecycle.replay(record)
    live={}
    entries=[]
    rows=record["events"]
    # In the historical collector the parent might have resumed before the initial
    # child stop. Generate a fresh synthetic trace with immediate newborn enrollment.
    reordered=[]
    for row in rows:
        kind,tid,birth,*_=row
        if kind=="counter_start":
            continue
        reordered.append(row)
        if kind in ("root","fork","vfork","clone"):
            reordered.append(["counter_start",tid,birth])
    for i,row in enumerate(reordered):
        kind,tid,birth,*_=row
        if kind=="counter_stop":
            del live[birth]
        if kind!="counter_start":
            continue
        live[birth]=0
        def observe():
            sweep=[]
            for key in live:
                if key not in (birth,tree[birth]["parent"]):
                    live[key]=min(tree[key]["instructions"],live[key]+1)
                sweep.append([key,live[key],1,1])
            return sweep
        entries.append(dict(event=i+1,birth=birth,before=observe(),after=observe()))
    record.update(format=lifecycle.SWEPT,events=reordered,birth_samples=entries)
    return record


class BirthSweeps(unittest.TestCase):
    def test_anchor_and_interval(self):
        original,host=inputs("admitted")
        record=add_synthetic_sweeps(original)
        result=exchange(record,host)
        self.assertEqual(result["opening_birth"],19)
        self.assertGreater(result["closing_birth"],21)
        tree=lifecycle.replay(record)
        left=cut(record,tree,result["opening_birth"])
        right=cut(record,tree,result["closing_birth"])
        for birth,task in tree.items():
            inner=result["between"]["per_task"][birth]
            for actual_a in left[birth]:
                for actual_b in right[birth]:
                    self.assertLessEqual(inner[0],actual_b-actual_a)
                    self.assertLessEqual(actual_b-actual_a,inner[1])
            if birth in (19,20,21):
                self.assertEqual(inner,[task["instructions"]]*2)
        self.assertEqual(result["terminal"],sum(t["instructions"] for t in tree.values()))
        lo,hi=result["between"]["bounds"]
        self.assertEqual(comparison(result,result),[lo-hi,hi-lo])
        with self.assertRaisesRegex(ValueError,"out-of-order"):
            interval(right,left)

    def test_reject_invalid_sweeps(self):
        base=add_synthetic_sweeps(inputs("refused")[0])
        def wrong(mut):
            record=copy.deepcopy(base)
            mut(record["birth_samples"])
            with self.assertRaises(ValueError):
                lifecycle.replay(record)
        wrong(lambda s:s.pop())
        wrong(lambda s:s[2].update(event=s[2]["event"]+1))
        wrong(lambda s:s[3]["before"].pop())
        wrong(lambda s:s[3]["after"][0].__setitem__(0,2))
        wrong(lambda s:s[0]["after"][0].__setitem__(1,1))
        wrong(lambda s:s[3]["before"][0].__setitem__(2,2))
        wrong(lambda s:s[3]["before"][0].__setitem__(1,2**64))
        wrong(lambda s:s[0]["after"][0].__setitem__(0,True))
        sample=next(i for i,e in enumerate(base["birth_samples"]) if e["after"][0][1]>0)
        wrong(lambda s:s[sample]["after"][0].__setitem__(1,0))
        wrong(lambda s:s[-1]["after"][0].__setitem__(1,2**64-1))
        wrong(lambda s:s[-1]["after"][-1].__setitem__(1,1))
        wrong(lambda s:s[0].update(before=[[1,1,1,1]],after=[[1,1,1,1]]))

    @unittest.skipUnless(os.getenv("V3_HOST_INSTRUCTION_PMU")=="1","requires host user instruction PMU")
    def test_real_host_sweeps(self):
        command=[sys.executable,"-c",
                 "import subprocess,threading; t=threading.Thread(target=lambda:sum(range(10000)));"
                 "t.start(); subprocess.run(['true'],check=True); t.join()"]
        record,code=lifecycle.capture(command,True,birth_sweeps=True)
        self.assertEqual(code,0)
        self.assertGreaterEqual(len(record["birth_samples"]),3)
        self.assertEqual(lifecycle.summarize(record)["counted_lifetimes"],len(record["birth_samples"]))
