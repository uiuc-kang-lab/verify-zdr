"""Independent finite execution of the certificate and stopped observer on public rows."""


def watched(tokens):
    return tuple(('watched', token) for token in tokens)


def stream(arm, decision, stop):
    common, rows = arm
    history = watched(common)
    if stop <= len(history) or decision == 'hold':
        return history
    index = 256 if decision == 'eof' else decision
    events, report = rows[index]
    return history + (('act', decision),) + watched(events) + (('terminal', tuple(report)),)


def observe(word, stop):
    """The stopping rule asks to stop after exactly stop items, including zero."""
    seen = []
    by_rule, terminal = stop == 0, False
    for event in word:
        if by_rule or terminal:
            break
        seen.append(event)
        by_rule, terminal = len(seen) == stop, event[0] == 'terminal'
    return tuple(seen), by_rule, terminal


def paid(left, right, stop, depth, tickets):
    """At each step, validate the left chain against each arm's own next cell."""
    h = ()
    for level in range(depth + 1):
        by_rule = len(h) == stop
        terminal = bool(h and h[-1][0] == 'terminal')
        if by_rule or terminal:
            return tickets, (h, by_rule, terminal)
        if level == depth:
            return 0, None
        for word in (left, right):
            if word[:len(h)] != h:
                raise ValueError('absent prefix')
        next_left = left[len(h)] if len(h) < len(left) else None
        next_right = right[len(h)] if len(h) < len(right) else None
        if next_right != next_left:
            raise ValueError('incompatible conditional edge')
        if next_left is None:
            return tickets, (h, False, False)
        h += (next_left,)


def check_vectors(native, snow):
    decisions = [*range(256), 'eof', 'hold']
    total, stop_checks, terminals, exhaustion = 0, 0, 0, 0
    for d in decisions:
        left_base, right_base = stream(native, d, float('inf')), stream(snow, d, float('inf'))
        for stop in range(len(left_base) + 2):
            left, right = stream(native, d, stop), stream(snow, d, stop)
            result = paid(left, right, stop, len(left) + 1, 3)
            if result != (3, observe(left_base, stop)) or result != (3, observe(right_base, stop)):
                raise ValueError(f'public cut or credit differs for {d} at {stop}')
            stop_checks += 1
            if stop == len(left_base)+1:
                total += result[0]
                terminals += int(result[1][2])
                exhaustion += int(not result[1][2] and not result[1][1])
    if (total, terminals, exhaustion) != (len(decisions)*3, 257, 1):
        raise ValueError('wrong terminal/exhaustion coverage')
    if paid(watched(native[0]),watched(snow[0]),float('inf'),len(native[0]),3) != (0,None):
        raise ValueError('a truncated Hold certificate claimed full credit')
    # With the same half/half next law on both arms, a one-ticket prefix cannot
    # allocate either edge. Two tickets permit one each.
    caps = [sum(m * count // 2 for count in (1,1)) for m in (1,2)]
    if caps != [0,2]:
        raise ValueError('integer fit example failed')
    return {'decision_paths': len(decisions), 'public_stop_depth_checks': stop_checks,
            'never_stop_terminal': terminals, 'never_stop_active_exhaustion': exhaustion,
            'illustrative_three_tickets_per_seed_total': total,
            'hold_without_exhaustion_level_credit': 0, 'mixed_half_half_credit_at_mass_1_and_2': caps}
