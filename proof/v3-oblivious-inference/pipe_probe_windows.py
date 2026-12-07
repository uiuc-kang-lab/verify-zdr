"""Receipt-relative kernel probe comparisons for a completed, bounded, atomic output."""
import select

from dispatcher_reads import merge_windows


def observed_close(stage, guard, reads, masks):
    # Both enrolled writers must close. Additional references may survive them.
    # A positive-demand EOF or a successful raw POLLHUP supplies an upper bound.
    lo = max(stage["writer_close_begin_ns"], guard["begin_ns"])
    hi = reads["read_return_ns"][-1]
    if len(masks) != len(reads["read_return_ns"]):
        raise ValueError("different number of recipient polls and reads")
    for i,mask in enumerate(masks):
        if mask is None:
            continue
        if mask & select.POLLHUP:
            hi = min(hi,reads["read_start_ns"][i])
        else:
            lo = max(lo,reads["select_start_ns"][i])
    return [lo,hi]


def release_windows(stage, close_bounds, origin):
    def relative(bounds):
        lo, hi = bounds
        if lo > hi:
            raise ValueError("reversed kernel release bracket")
        # Samples have integer-nanosecond precision. At a tie with the last
        # sample, retain the possibility that the probe preceded the effect.
        return [lo-origin, hi-origin+1]

    close = relative(close_bounds)
    write = stage["publication_bracket_ns"]
    if (write is None) != (stage["bytes"] == 0):
        raise ValueError("inconsistent atomic output width")
    if write is not None:
        write = relative(write)
        if write[0] > close[1]:
            raise ValueError("publication cannot precede final close")
        write[1] = min(write[1], close[1])
        close[0] = max(close[0], write[0])
    return dict(publish=write, close=close)


def writer_close_lag(stage, guard, close_bounds):
    """Bound the final writer release relative to each enrolled close in this epoch.

    The raw EOF and poll bounds may include releases by additional holders.
    The stage can also outlive the guard. Only time after both enrolled closes
    requires a surviving reference beyond those two.

    As in release_windows, the cut for an effect sampled at its upper endpoint
    can be one tick later if that sample preceded the effect at the same time.
    Both ends of each reported integer-nanosecond interval are included.
    """
    stage_lo, stage_hi = stage["writer_close_begin_ns"], stage["writer_close_end_ns"]
    guard_lo, guard_hi = guard["begin_ns"], guard["end_ns"]
    close_lo, close_hi = close_bounds
    if stage_lo > stage_hi or guard_lo > guard_hi or close_lo > close_hi:
        raise ValueError("reversed writer release bracket")
    stage_hi += 1
    guard_hi += 1
    close_hi += 1
    close_lo = max(close_lo, stage_lo, guard_lo)
    if close_lo > close_hi:
        raise ValueError("last writer release precedes an enrolled close")

    # To minimize lag, take the earliest possible final release and the
    # latest enrolled release up to that cut. For the maximum, the latest
    # final release can coexist with the earliest enrolled releases.
    return dict(after_guard_ns=[max(0, close_lo - guard_hi), close_hi - guard_lo],
                after_both_enrolled_ns=[max(0, close_lo - max(stage_hi, guard_hi)),
                                        close_hi - max(stage_lo, guard_lo)])


def phases(windows, at, cursor):
    publish, close = windows["publish"], windows["close"]
    for appended in (False, True):
        if cursor and not appended:
            continue
        if appended and (publish is None or at < publish[0]):
            continue
        if not appended and publish is not None and at >= publish[1]:
            continue
        if at < close[1]:
            yield appended, False
        if close[0] <= at and (appended or publish is None):
            yield appended, True


def replies(windows, at, body, cursor, op):
    results = set()
    for appended, closed in phases(windows,at,cursor):
        queued = len(body)-cursor if appended else 0
        if op == "count":
            results.add(queued)
        elif op == "poll":
            results.add((queued>0,closed))
        elif op == "read_one":
            results.add(body[cursor:cursor+1] if queued else (b"" if closed else None))
        else:
            raise ValueError("unknown pipe observation")
    return results


def compare(left, right, body):
    endpoints = sorted({t for windows in (left,right) for bracket in windows.values()
                        if bracket is not None for t in bracket})
    result = {}
    for name, cursor in (("before_first_read",0),("after_drain",len(body))):
        result[name] = {}
        for op in ("poll","count","read_one"):
            possible, certain = [], []
            for start, end in zip(endpoints,endpoints[1:]):
                a, b = (replies(w,start,body,cursor,op) for w in (left,right))
                if not a or not b:
                    continue
                if len(a | b)>1:
                    possible.append((start,end))
                if a.isdisjoint(b):
                    certain.append((start,end))
            result[name][op] = dict(possible_ns=merge_windows(possible),certain_ns=merge_windows(certain))
    return dict(genuine=left,cover=right,**result)


def common_effect_schedule(left, right):
    """Earliest joint integer cuts consistent with both arms at the chosen origin."""
    a, b = left["publish"], right["publish"]
    if (a is None) != (b is None):
        return None
    publish = None
    close = max(left["close"][0], right["close"][0])
    if a is not None:
        publish = max(a[0], b[0])
        if publish > min(a[1], b[1]):
            return None
        close = max(publish, close)
    if close > min(left["close"][1], right["close"][1]):
        return None
    return dict(publish_ns=publish, close_ns=close)


def joint_origin_schedule(genuine, cover, genuine_receipt_ns, cover_receipt_ns):
    """Minimize the largest effect-time difference across both clock origins.

    Windows and receipt instants are relative to each arm's public cutoff.
    release_windows has tightened each arm so the lower endpoints are ordered,
    as are the upper endpoints. Effects may coincide at an integer cut.
    """
    if (genuine["publish"] is None) != (cover["publish"] is None):
        raise ValueError("different sets of pipe effects")
    effects = ("close",) if genuine["publish"] is None else ("publish", "close")
    shift = genuine_receipt_ns - cover_receipt_ns
    error = (abs(shift) + 1) // 2
    for arm in (genuine, cover):
        if any(arm[k][0] > arm[k][1] for k in effects):
            raise ValueError("reversed effect bounds")
        if len(effects) == 2 and any(arm["publish"][i] > arm["close"][i] for i in (0, 1)):
            raise ValueError("expected ordered effect bounds")
    for k in effects:
        # Possible genuine-minus-cover differences must intersect both
        # [-error, error] at cutoff and [shift-error, shift+error] at receipt.
        low = genuine[k][0] - cover[k][1]
        high = genuine[k][1] - cover[k][0]
        error = max(error, low - min(0, shift), max(0, shift) - high)
    low_difference = max(0, shift) - error
    high_difference = min(0, shift) + error
    cuts = {}
    for k in effects:
        g, c = genuine[k][0], cover[k][0]
        cuts[k] = dict(genuine_ns=max(g, c + low_difference),
                       cover_ns=max(c, g - high_difference))
    return dict(genuine_receipt_after_cutoff_ns=genuine_receipt_ns,
                cover_receipt_after_cutoff_ns=cover_receipt_ns,
                minimum_max_effect_difference_ns=error, cutoff_relative_effects=cuts)


def receipt_timer_fit(rows):
    """Fit max(cutoff + floor, receipt + delay) to one effect across epochs."""
    if not rows:
        return None
    if any(lo > hi for _, lo, hi in rows):
        raise ValueError("reversed effect bounds")
    floor = min(hi for _, _, hi in rows)
    delay = min(hi - offset for offset, _, hi in rows)
    # Each upper endpoint bounds both constants. Their componentwise maximum
    # gives the latest allowed prediction in every epoch simultaneously.
    times = [max(floor, offset + delay) for offset, _, _ in rows]
    shortfall = max(max(0, lo - t) for (_, lo, _), t in zip(rows, times))
    return dict(fits=floor >= 0 and delay >= 0 and shortfall == 0,
                cutoff_floor_ns=floor, receipt_delay_ns=delay,
                largest_lower_endpoint_shortfall_ns=shortfall, predicted_after_cutoff_ns=times)


def covering_receipt_timer(rows):
    """Minimize worst absolute error over every integer cut in every bracket."""
    if not rows:
        return None
    if any(lo > hi for _, lo, hi in rows):
        raise ValueError("reversed effect bounds")
    floor = min(lo for _, lo, _ in rows)
    delay = min(lo - offset for offset, lo, _ in rows)
    # At error E every prediction must be <= lo + E. Raising both largest
    # admissible constants by E gives the latest such prediction in each row.
    gap = max(hi - max(floor, offset + delay) for offset, _, hi in rows)
    radius = max(-floor, -delay, (gap + 1) // 2)
    floor += radius
    delay += radius
    predictions = [max(floor, offset + delay) for offset, _, _ in rows]
    return dict(radius_ns=radius, cutoff_floor_ns=floor, receipt_delay_ns=delay,
                predicted_after_cutoff_ns=predictions)


def archived_effect_rows(pairs):
    effects = {"publish": [], "close": []}
    for pair in pairs:
        for role in ("genuine", "cover"):
            receipt = pair["receipt_relative_kernel_probes"][role]
            cutoff = pair["cutoff_relative_kernel_probes"][role]
            offset = cutoff["close"][0] - receipt["close"][0]
            for effect, rows in effects.items():
                bounds = cutoff[effect]
                expected = None if bounds is None else [t - offset for t in bounds]
                if expected != receipt[effect]:
                    raise ValueError("clock origins do not describe the same effect brackets")
                if bounds is not None:
                    rows.append((offset, *bounds))
    return effects


def fit_archived_pairs(pairs):
    effects = archived_effect_rows(pairs)
    fitted = {effect: receipt_timer_fit(rows) for effect, rows in effects.items()}
    for effect, rows in effects.items():
        if rows:
            fitted[effect]["covering_timer"] = covering_receipt_timer(rows)
    return fitted


def evaluate_covering_timers(fitted, pair):
    """Evaluate previously fixed constants against a separately supplied pair."""
    rows = archived_effect_rows([pair])
    result = {}
    for effect, epochs in rows.items():
        if not epochs:
            continue
        if fitted[effect] is None:
            raise ValueError("no training bracket for " + effect)
        timer = fitted[effect]["covering_timer"]
        # Paired replay requires equal output, so an effect present on this
        # pair has one bracket in each role.
        if len(epochs) != 2:
            raise ValueError("holdout pair has different pipe effects")
        result[effect] = {}
        for role, (offset, lo, hi) in zip(("genuine", "cover"), epochs):
            predicted = max(timer["cutoff_floor_ns"], offset + timer["receipt_delay_ns"])
            nearest = max(0, lo - predicted, predicted - hi)
            farthest = max(abs(lo - predicted), abs(hi - predicted))
            result[effect][role] = dict(predicted_after_cutoff_ns=predicted,
                nearest_error_ns=nearest, farthest_error_ns=farthest,
                some_cut_covered=nearest <= timer["radius_ns"], all_cuts_covered=farthest <= timer["radius_ns"])
    return result


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    cli = argparse.ArgumentParser(description="Fit shared receipt and cutoff timing parameters to paired reports.")
    cli.add_argument("pairs", type=Path, nargs="+")
    cli.add_argument("--holdout", type=Path, help="evaluate the fitted covering timers on a separate paired report")
    args = cli.parse_args()
    fitted = fit_archived_pairs([json.loads(path.read_bytes()) for path in args.pairs])
    if args.holdout is not None:
        print(json.dumps(evaluate_covering_timers(fitted, json.loads(args.holdout.read_bytes())), indent=2))
    else:
        print(json.dumps(fitted, indent=2))
