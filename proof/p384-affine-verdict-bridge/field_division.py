"""Instantiate the checked wide-division schedule at the field and its real output alias."""
import inspect
from unittest.mock import patch


def alias_schedule(driver, prime):
    # The predecessor stores its parameters as module constants. Specialize its
    # original proof body, preserving every native step, assertion and SMT goal.
    source = inspect.getsource(driver.schedule)
    changes = (
        ("if obj!=DST:", "if obj!=DST or obj==SRC:"),
        ("m.run(0x3a37a4,EXIT,call)",
         """# The native numerator copy and all quotient windows are finished.
    # Only the final copying suffix may now overwrite the original numerator.
    m.readonly.remove((SRC,SRC+24))
    m.readonly.remove((DATA[SRC],DATA[SRC]+8*t))
    m.run(0x3a37a4,EXIT,call)"""),
    )
    for old, new in changes:
        if source.count(old) != 1:
            raise ValueError("wide-division adapter no longer matches the pinned body")
        source = source.replace(old, new)
    namespace = dict(vars(driver), DST=driver.SRC, N=prime)
    exec(compile(source, "<field-division-with-numerator-as-output>", "exec"), namespace)
    return namespace["schedule"]


def replay(solver, entries, code, prime, driver, kernel):
    if (prime >> 256) != (1 << 128) - 1:
        raise ValueError("original quotient estimator requires two leading all-one limbs")
    schedule = alias_schedule(driver, prime)
    with patch.object(kernel, "N", prime):
        kernel.math_digit(solver)
        kernel.next_window_bound(solver)
        counts = []
        for width in range(13):
            expected = kernel.recurrence(solver, width)
            actual = schedule(solver, code, entries, width)
            if expected != actual:
                raise ValueError("field division traversed different quotient windows")
            counts.append(actual)
        kernel.math_digit(solver, wrong=True)
    return counts
