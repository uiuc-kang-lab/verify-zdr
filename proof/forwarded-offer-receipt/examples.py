"""Exact finite-law examples. These are illustrative parameters and mathematical test vectors."""
from fractions import Fraction

ALPHABET = 2**251
OFFSET = 27742317777372353535851937790883648493


def compare(histories, real, defect=Fraction(0)):
    """Weight, frozen bank size, exceptional count per clamped alphabet."""
    if not histories or sum(w for w,_,_ in histories)<=0 or not 0<=real<=1 or not 0<=defect<=1:
        raise ValueError('empty law or invalid probability')
    possible=0
    total=0
    for w,m,bad in histories:
        if any(type(v) is not int or v<0 for v in (w,m,bad)) or bad>ALPHABET:
            raise ValueError('invalid integer history')
        possible+=w*min(ALPHABET,2*m+bad)
        total+=w*ALPHABET
    ideal=min(Fraction(1),Fraction(possible,total)+defect)
    return {'ideal_upper':str(ideal),'advantage_lower':str(max(Fraction(0),real-ideal))}


def examples():
    # Corresponding quotient classes from classify, not native or production samples.
    assert 0<OFFSET<ALPHABET and OFFSET%2==1
    class_of=lambda i:min(i,OFFSET-i) if i<=OFFSET else i
    assert class_of(0)==class_of(OFFSET) and class_of(OFFSET+1)==OFFSET+1
    empty=compare([(3,0,0)],Fraction(5,11))
    two=compare([(1,1,0),(2,0,1)],Fraction(1,2))
    stopped=compare([(1,0,ALPHABET)],Fraction(1,2))
    assert empty=={'ideal_upper':'0','advantage_lower':'5/11'}
    assert Fraction(two['ideal_upper'])==Fraction(4,3*ALPHABET)
    assert stopped=={'ideal_upper':'1','advantage_lower':'0'}
    return {'hypothetical_empty_bank':empty,'hypothetical_weighted_histories':two,
            'unassociated_whole_population':stopped,'two_distinct_preimages':[0,OFFSET]}
