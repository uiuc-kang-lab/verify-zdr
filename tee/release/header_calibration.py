"""Compare finite distributions of public response-header bytes with partial coverage."""
from collections import Counter


def coverage(known, reference, actual_total):
    """Bound normalized total variation when each known count is a certified lower count.

    The caller supplies the actual total in the same units as the lower counts.
    Reference tickets can have a different denominator. All arithmetic is exact.
    """
    if type(actual_total) is not int or actual_total <= 0:
        raise ValueError('actual header weight must be a positive integer')
    for counts in (known, reference):
        if any(not isinstance(label, bytes) or type(n) is not int or n < 0 for label, n in counts.items()):
            raise ValueError('expected public byte strings with nonnegative integer weights')
    known_total, reference_total = sum(known.values()), sum(reference.values())
    if known_total > actual_total or reference_total == 0:
        raise ValueError('invalid covered or reference header weight')
    denominator = actual_total * reference_total
    common = sum(min(n * reference_total, reference.get(label, 0) * actual_total)
                 for label, n in known.items())
    return {'actual_total': actual_total, 'known_total': known_total, 'reference_total': reference_total,
            'common_numerator': common, 'tv_upper_numerator': denominator - common, 'denominator': denominator}


def archive_bounds(projection):
    """Each of the two named schedules has one ticket in this local replay."""
    result = {}
    for phase in ('first_accepted_chunk', 'complete_header'):
        labels = {}
        for profile, rows in projection.items():
            labels[profile] = [bytes.fromhex(header)[:cuts[0]] if phase == 'first_accepted_chunk'
                               else bytes.fromhex(header) for header, cuts in rows]
        reference = Counter(labels['original'])
        held_out = labels['framed']
        result[phase] = {
            'honest_schedule_only': coverage(Counter(held_out[:1]), reference, len(held_out)),
            'both_schedules': coverage(Counter(held_out), reference, len(held_out)),
        }
    return result
