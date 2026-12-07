"""Small independent exact count checks for both guess orientations and rejection votes."""
from fractions import Fraction

def exercise():
    instances = 0
    # Each fixed reference law has mass 3. Both pairs share the same public
    # mixture (two thirds token 10, one third token 20), including at equality.
    n = 2**32
    for u, v in ((2, 2), (3, 1), (1, 3)):
        assert Fraction(u+v,6) == Fraction(2,3)
        for a, b in ((2, 4), (5, 3), (1, 1)):
            for x in range(a+1):
                for y in range(b+1):
                    left, right, middle = abs(3*x-a*u), abs(3*y-b*v), abs(u-v)
                    for accept_on_reject in (False, True):
                        sim = (n//3)*2+(n%3)*int(accept_on_reject)
                        for mass, votes, issuer in ((a,x,left),(b,y,right)):
                            allowed = Fraction((n-1)*(2*issuer+mass*middle)+6*mass, 6*mass*n)
                            assert abs(Fraction(votes,mass)-Fraction(sim,n)) <= allowed
                        direct = Fraction(b*left+a*b*middle+a*right, 6*a*b)
                        for correct in (Fraction(x,a)+1-Fraction(y,b), 1-Fraction(x,a)+Fraction(y,b)):
                            assert correct/2 <= Fraction(1,2)+direct
                        instances += 1
    return {"active_cases_and_reject_votes":instances, "paired_reference_yes":[[2,2],[3,1],[1,3]],
            "common_weight":3,"uniform_words":n,"first_rejection":n-1,
            "public_prefixes":[17,23],"compiled_observations":28}
