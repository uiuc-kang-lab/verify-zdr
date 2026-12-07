"""Draw one public qualification arm after the late-input opening."""
from secrets import randbits

from late_input_control import MARKER, PROFILE

SELECTION = "uniform-bit-at-input-opening-v1"
ARMS = ("admitted", "refused")


def draw_bit(report):
    if (report.get("input_boundary") != PROFILE or
            type(report.get(MARKER)) is not int or report[MARKER] <= 0 or
            "public_opening_flights_sha256" not in report):
        raise ValueError("random fixture requires a completed input-opening marker")
    if "public_synthetic_fixture" in report:
        raise ValueError("public fixture already selected")
    return randbits(1)


def draw(report):
    """Historical eager reporting for standalone comparisons."""
    bit = draw_bit(report)
    arm = ARMS[bit]
    report.update(public_fixture_selection=SELECTION, public_synthetic_fixture=arm)
    return bit
