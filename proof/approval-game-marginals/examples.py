"""Exact illustrative finite tickets. These labels are hypothetical source outcomes."""
from fractions import Fraction
from itertools import product

def evaluate(real_counts, attempts, threshold, ideal, games, allocation, defects):
    real_total=sum(w for seq,w in real_counts)
    itotal=sum(w for _,w in ideal)
    gtotal=sum(w for _,w in games)
    if not 0 <= threshold < attempts or min(real_total,itotal,gtotal)<=0:
        raise ValueError('invalid threshold or population')
    if any(len(seq)>attempts or w<0 for seq,w in real_counts):
        raise ValueError('invalid source population')
    if len(allocation)!=len(ideal) or any(len(row)!=len(games) for row in allocation):
        raise ValueError('invalid matrix shape')
    if any(w<0 for _,w in ideal+games) or any(a<0 for row in allocation for a in row):
        raise ValueError('negative mass')
    charge=0
    for i,(hit,weight) in enumerate(ideal):
        row=allocation[i]
        left=weight*gtotal-sum(row)
        if left<0:raise ValueError('ideal row overspent')
        if hit:
            charge+=left
            for j,a in enumerate(row):
                if defects.get((i,j)):charge+=a
                elif a and not games[j][0]:raise ValueError('matched passing cell needs a game loss')
    for j,(_,weight) in enumerate(games):
        if sum(row[j] for row in allocation)>weight*itotal:raise ValueError('game column overspent')
    distinct=lambda seq: set(x for x in seq if x is not None)
    raw=sum(w*sum(x is not None for x in seq) for seq,w in real_counts)
    repeat=sum(w*(sum(x is not None for x in seq)-len(distinct(seq))) for seq,w in real_counts)
    fair=Fraction(raw-repeat,real_total)
    real=Fraction(sum(w for seq,w in real_counts if len(distinct(seq))>threshold),real_total)
    ibit=Fraction(sum(w for hit,w in ideal if hit),itotal)
    loss=Fraction(sum(w for hit,w in games if hit),gtotal)
    u=Fraction(charge,itotal*gtotal)
    real_floor=max(Fraction(),(fair-threshold)/(attempts-threshold))
    floor=max(Fraction(),real_floor-u-loss)
    if ibit>u+loss or real_floor>real or abs(real-ibit)<floor:
        raise ValueError('invalid integer bound')
    return {'totals':[real_total,itotal,gtotal],'approval_occurrence_mass':raw,'repeat_mass':repeat,
            'mean_distinct':str(fair),'real_threshold_floor':str(real_floor),'real_threshold_rate':str(real),
            'ideal_threshold_rate':str(ibit),'unpaid_units':charge,'unpaid_rate':str(u),
            'single_game_loss':str(loss),'advantage_floor':str(floor)}

def run():
    real=[([0,1,2],3),([0,0,None],2)]
    ideal=[(True,1),(True,1),(False,4)]
    games=[(True,1),(True,1),(False,5),(False,3)]
    matrix=[[6,0,2,0],[0,6,0,2],[0,0,3,0]]
    bad={(0,2):{'unmatched'},(1,3):{'capacity','hardware'}}
    result=evaluate(real,3,1,ideal,games,matrix,bad)
    assert result['unpaid_units']==8 and result['advantage_floor']=='4/15'
    assert result['approval_occurrence_mass']==13 and result['repeat_mass']==2
    for extra,row,col,expected in [(5,0,2,'ideal row overspent'),(1,2,0,'game column overspent')]:
        changed=[r[:] for r in matrix]
        changed[row][col]+=extra
        try:evaluate(real,3,1,ideal,games,changed,bad)
        except ValueError as e:assert str(e)==expected
        else:raise AssertionError('double spending was accepted')
    # Independently expand each admissible 2x2 binary matrix into a list of
    # individual allocated and unallocated tickets. This includes zero weights
    # in the component distributions and uncovered non-passing rows.
    checked=0
    for assign in product(range(2),repeat=4):
        cells=[list(assign[:2]),list(assign[2:])]
        for ide in product(range(3),repeat=2):
            for gam in product(range(3),repeat=2):
                I=sum(ide);G=sum(gam)
                if not I or not G:continue
                if any(sum(cells[i])>ide[i]*G for i in range(2)):continue
                if any(sum(cells[i][j] for i in range(2))>gam[j]*I for j in range(2)):continue
                for d0,d1 in product([False,True],repeat=2):
                    if cells[0][1] and not d1:continue
                    flags={(0,0):d0,(0,1):d1}
                    got=evaluate(real,3,1,[(True,ide[0]),(False,ide[1])],
                                 [(True,gam[0]),(False,gam[1])],cells,flags)
                    flat=[]
                    for i in range(2):
                        for j in range(2):flat.extend([i==0 and bool(flags.get((i,j)))]*cells[i][j])
                        flat.extend([i==0]*(ide[i]*G-sum(cells[i])))
                    assert len(flat)==I*G and sum(flat)==got['unpaid_units']
                    checked+=1
    return {'hypothetical':result,'small_integer_allocations':checked,
            'overspend_rejections':['ideal row','whole game column'],'observed_deployment_approvals':0}
