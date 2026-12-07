import json
import unittest
from pathlib import Path
from private_completion_counts import compare,exchange,finished_preparation,necessary_work


def samples(name,admitted,refused):
    return name,{1:admitted},{2:refused}


class PrivateCompletionCounts(unittest.TestCase):
    def test_prepared_cli_descendants_finish_before_exchange(self):
        tasks={1:dict(parent=0),2:dict(parent=1),3:dict(parent=2),4:dict(parent=3),5:dict(parent=1)}
        stops={1:42,2:9,3:10,4:11,5:40}
        finished_preparation(tasks,2,stops,12)
        with self.assertRaisesRegex(ValueError,"descendant overlaps"):
            finished_preparation(tasks,2,stops | {4:13},12)

    def test_archived_pair_includes_early_manager_exit(self):
        archive=Path(__file__).resolve().parent/"private-completion-fixture"
        reports=[]
        for arm in ("admitted","refused"):
            path=archive/arm
            host=json.loads((path/"host.json").read_bytes())
            record=json.loads((path/"host-lifecycle.json").read_bytes())
            challenge=(path/"caller-public-evidence.bin").read_bytes()[:32].hex()
            reports.append(exchange(record,host,challenge))
            substituted=dict(host,caller_launch_profile="prepared-detached-v1")
            with self.assertRaisesRegex(ValueError,"unexpected attached caller"):
                exchange(record,substituted,challenge)
            with self.assertRaises(ValueError):
                exchange(record,host,"00"*32)
            with self.assertRaises(ValueError):
                exchange(record,dict(host,caller_cli_pid=host["service"]["ProcessID"]),challenge)
        for index,expected in enumerate((53368885,59514420)):
            summary,points=reports[index]
            roles=summary["exchange_host_by_role"]
            self.assertEqual(roles["caller_cli"],[expected,expected])
            self.assertEqual(sum(value[0] for value in roles.values()),
                             (61498931,67663999)[index])
        result=compare(*reports)
        self.assertEqual(result["comparable_interior_prefix"],4)
        self.assertEqual(result["from_proxy_birth"][-1]["required_guest_difference"],[-6165068]*2)
        work=result["necessary_guest_work_for_equal_increments"]
        self.assertEqual([work[a]["instructions"] for a in ("admitted","refused")],[6173531,8463])

    def test_opposite_differences_accumulate_before_equal_endpoint(self):
        cuts=[samples("start",(0,0),(0,0)),samples("x",(30,30),(5,5)),samples("end",(50,50),(50,50))]
        work=necessary_work(cuts)
        self.assertEqual(work["admitted"]["instructions"],25)
        self.assertEqual(work["refused"]["instructions"],25)
        self.assertEqual(work["refused"]["cuts"],["start","x","end"])

    def test_uncertain_intermediate_sample_can_be_skipped(self):
        cuts=[samples("start",(0,0),(0,0)),samples("wide",(2,8),(3,9)),samples("end",(15,15),(10,10))]
        work=necessary_work(cuts)
        self.assertEqual(work["refused"],dict(instructions=5,cuts=["start","end"]))

    def test_different_birth_order_keeps_only_common_prefix_and_teardown(self):
        def capture(labels):
            return dict(tasks=5),[(label,{1:(i,i)}) for i,label in enumerate(labels)]
        a=capture([("proxy",),("caller-cli",),("proxy","clone",0),("teardown",)])
        b=capture([("proxy",),("caller-cli",),("caller-cli","clone",0),("teardown",)])
        result=compare(a,b)
        self.assertEqual(result["comparable_interior_prefix"],1)
        self.assertEqual([r["cut"] for r in result["from_proxy_birth"]],[("caller-cli",),("teardown",)])
        self.assertEqual(result["from_proxy_birth"][-1]["required_guest_difference"],[0,0])


if __name__=="__main__":
    unittest.main()
