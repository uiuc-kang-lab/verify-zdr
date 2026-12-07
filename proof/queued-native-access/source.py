"""Export ghost facts at the original successful send/receive and governed worker calls."""
def extend(entry):
    from assemble import post
    lane=entry.with_name("application_lane.rs")
    def completed(owner):
        return (f"crate::queued::classified(old({owner}).finished(),final({owner}).finished(),"
                f"final({owner}).applications())")
    for file in ("flight_history.rs","first_read_pool.rs","flight_sessions.rs"):
        post(entry.with_name(file),"application_entered",completed("self"))
    for method in ("received_entered","seal_entered"):
        post(lane,method,completed("sessions"))
    post(entry,"advance_entered",completed("sessions"))
    post(entry,"step_entered",completed("self"))
    post(entry,"perform_observed_entered","crate::queued::application_step(old(self),final(self),&op)")
    post(entry,"tick","crate::queued::application_step(&old(self).machine(),&final(self).machine(),&op)")
    post(entry,"execute","crate::queued::application_step(&old(self).quota().machine(),&final(self).quota().machine(),&job.op())")
    # The free function serve invokes the checked worker on the selected original input.
    text=entry.read_text()
    anchor="    ensures final(board).valid(),final(worker).valid(),final(board).runs()==final(worker).runs(),\n        final(board).surface()==old(board).surface(),"
    if text.count(anchor)!=1:
        raise ValueError("changed selected service call")
    text=text.replace(anchor,"    ensures ran ==> crate::queued::application_step(&old(worker).quota().machine(),&final(worker).quota().machine(),&old(board).input(id)),\n        final(board).valid(),final(worker).valid(),final(board).runs()==final(worker).runs(),\n        final(board).surface()==old(board).surface(),")
    entry.write_text(text)
