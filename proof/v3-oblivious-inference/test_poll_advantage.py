import unittest
from fractions import Fraction
from itertools import combinations

from poll_advantage import optimal_polls


def atom(p,c,l,r):
    return dict(publication_ns=p,closure_ns=c,genuine=l,cover=r)


class PollAdvantageTest(unittest.TestCase):
    def test_correlated_exits(self):
        rows=[atom(0,2,"1/2",0),atom(1,3,"1/2",0),
              atom(0,3,0,"1/2"),atom(1,2,0,"1/2")]
        for k,expected in enumerate(("0","0","1")):
            result=optimal_polls(rows,k)
            self.assertEqual(result["advantage"],expected)
            self.assertEqual(result["full_joint_tv"],"1")
        self.assertEqual(result["first_poll_ns"],0)

    def test_adaptive_second_poll_improves_on_every_fixed_pair(self):
        left=[(2,3),(1,4),(4,4),(1,5)]
        right=[(1,3),(2,5),(0,5),(4,5)]
        rows=[atom(p,c,"1/4",0) for p,c in left]+[atom(p,c,0,"1/4") for p,c in right]
        def discrepancy(group):
            return sum(1 if (p,c) in left else -1 for p,c in group)
        def partition(group,t):
            bins={}
            for p,c in group:
                bins.setdefault((p<=t,c<=t),[]).append((p,c))
            return list(bins.values())
        def success(groups):
            return sum(max(0,discrepancy(g)) for g in groups)
        atoms=left+right
        fixed=max(success([h for g in partition(atoms,t) for h in partition(g,u)])
                  for t,u in combinations(range(6),2))
        adaptive=max(sum(max(success(partition(g,u)) for u in range(t,6))
                         for g in partition(atoms,t)) for t in range(6))
        self.assertEqual((fixed,adaptive),(2,3))
        self.assertEqual(Fraction(optimal_polls(rows,2)["advantage"]),Fraction(adaptive,4))

    def test_open_writer_and_empty_closure(self):
        rows=[atom(None,None,1,"1/3"),atom(None,0,0,"2/3")]
        self.assertEqual(optimal_polls(rows,1)["advantage"],"2/3")
        self.assertEqual(optimal_polls(rows,0)["advantage"],"0")

    def test_common_and_duplicate_mass(self):
        rows=[atom(-1,0,"1/2","1/4"),atom(-1,0,0,"1/4"),atom(2,None,"1/2","1/2")]
        self.assertEqual(optimal_polls(rows,10),dict(advantage="0",first_poll_ns=None,full_joint_tv="0"))

    def test_invalid_law(self):
        for row in (atom(1,0,1,1),atom(0,None,"-1",1),atom(None,None,1,0),atom(0,None,1.0,1)):
            with self.assertRaises(ValueError):
                optimal_polls([row],1)
