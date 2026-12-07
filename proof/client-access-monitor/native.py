"""Keep only instruction locations for the monitor and independently validate the fixture results."""
import re
from unittest.mock import patch

import observe
from sites import REQUEST, SITES, require

PATTERN = re.compile(r"^Trace \d+: [^\[]*\[[0-9a-f]+/([0-9a-f]+)/[0-9a-f]+/[0-9a-f]+\]", re.M)


def record(client, work, clang, lld, qemu, root, prior, monitored):
    emitted = []
    union = set(SITES) | monitored

    def public_locations(log):
        pcs = [int(word, 16) for word in PATTERN.findall(log)]
        require(pcs and all(pc in union for pc in pcs), "unexpected QEMU executed address")
        require(pcs.count(REQUEST) == 1, "missing or repeated request entry")
        emitted.append([pc for pc in pcs if pc in monitored])
        # Continue to run the predecessor's ordinary socket, status, digest and
        # numerical checks. They are external validation, separate from feed().
        return [SITES[pc] for pc in pcs[pcs.index(REQUEST):] if pc in SITES]

    with patch.object(observe, "SITES", union), patch.object(observe, "normal_trace", public_locations):
        cases = list(prior["executions"]["max"])
        result = observe.run(client, work, clang, lld, qemu, root, cases)
    require(result == prior["executions"], "extra instruction observations changed the selected fixture")
    streams = iter(emitted)
    runs = {cpu: {case: next(streams) for case in cases} for cpu in result}
    require(next(streams, None) is None, "unassigned native trace")
    return runs
