from finite import Ticket,Item,evaluate

def examples():
    source=lambda label,x=(),q=None,k=0:Ticket(label,k,tuple(x),q)
    e=(("context0","evidence"),);missing=(("context0","missing"),)
    def issue(w):
        for c,r in w:
            yield Item((c,"denied" if r=="denied" else "permitted"))
            if r!="denied":yield Item((c,r))
    def public(pre):return iter(pre)
    def never(seed,seen):return False
    def after_first(seed,seen):return bool(seen)
    def signal(pre,q):return [Item(q)]
    def no_signal(pre,q):return [Item("constant")]
    def forbidden(pre,q):raise AssertionError("closed execution consulted protected state")
    def result(l,r,ir=never,rule=never,suffix=signal):
        before=evaluate(l,r,issue,ir,public,rule)
        after=evaluate(l,r,issue,ir,public,rule,suffix)
        assert before=={k:after[k] for k in before}
        return after
    left=[(source(e,q="A"),2)];right=[(source(e,q="B"),3)]
    cases={"same_logs_different_sealed_state":result(left,right),"hidden_state_never_signalled":result(left,right,suffix=no_signal)}
    terminal=(Item("failure",True),)
    cases["explicit_terminal_erases_residual"]=result([(source(e,terminal,"A"),2)],[(source(e,terminal,"B"),3)],suffix=forbidden)
    cases["immediate_stop"]=result(left,right,rule=lambda k,seen:len(seen)==0,suffix=forbidden)
    cases["inside_authorization"]=result([(source(missing,issue(missing),"A"),2)],[(source(e,issue(e),"B"),3)],after_first,after_first,forbidden)
    cases["no_query_terminal_or_policy"]=result([(source((),(Item("Terminal"),)),1)],[(source((),(Item("Policy"),)),2)])
    cases["checkpoint_without_phase_tag"]=result([(source((),(Item("x"),),"y"),2)],[(source((),(Item("x"),Item("y"))),3)])
    cases["one_sided_open_fibres"]=result([(source((),(Item("a"),),0),6),(source((),(Item("a"),),1),4),(source((),(Item("b"),),0),2)],
                                          [(source((),(Item("a"),),0),2),(source((),(Item("a"),),1),2),(source((),(Item("b"),),0),8)])
    cases["seed_correlated_with_residual"]=result([(source(e,q=i,k=i),1) for i in range(2)],[(source(e,q=1-i,k=i),1) for i in range(2)])
    cases["empty_support"]=result([],[(source(e,q=1),0)])
    assert cases["same_logs_different_sealed_state"]["protected"]==cases["same_logs_different_sealed_state"]["actual"]==6
    assert cases["hidden_state_never_signalled"]["actual"]==0 and cases["hidden_state_never_signalled"]["protected"]==6
    assert cases["explicit_terminal_erases_residual"]["protected"]==cases["immediate_stop"]["protected"]==0
    assert cases["inside_authorization"]["responses"]==cases["inside_authorization"]["issuer_erased"]==6
    assert cases["no_query_terminal_or_policy"]["setup"]==2 and cases["no_query_terminal_or_policy"]["claims"]==0
    assert cases["checkpoint_without_phase_tag"]["boundary_erased"]==6 and cases["checkpoint_without_phase_tag"]["actual"]==0
    assert cases["one_sided_open_fibres"]["protected"]==0
    assert cases["seed_correlated_with_residual"]["actual"]==4
    return cases
