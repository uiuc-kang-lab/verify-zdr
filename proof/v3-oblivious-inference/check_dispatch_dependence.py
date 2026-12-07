"""Exercise the early/late write and close orders on an actual Linux pipe."""
import json
import os
import select


def read(reader, demand):
    try:
        return os.read(reader.fileno(), demand).hex()
    except BlockingIOError:
        return None


def run(early_write, early_close, record):
    r,w = os.pipe()
    with os.fdopen(r,"rb",buffering=0) as reader, os.fdopen(w,"wb",buffering=0) as writer:
        os.set_blocking(reader.fileno(),False)
        poller = select.poll()
        poller.register(reader,select.POLLIN)
        if early_write and writer.write(record) != len(record):
            raise ValueError("incomplete early write")
        first = read(reader,256)
        if not early_write and writer.write(record) != len(record):
            raise ValueError("incomplete late write")
        if early_close:
            writer.close()
        if first is None:
            events = poller.poll(0)
            second = events[0][1] if events else 0
            accepted = second == select.POLLIN
            expected = select.POLLIN | (select.POLLHUP if early_close else 0)
        else:
            second = read(reader,1)
            accepted = first != "" and second == ""
            expected = "" if early_close else None
        if first != (record.hex() if early_write else None) or second != expected or accepted != (early_write==early_close):
            raise ValueError("recipient observations differ from the two-slot proof")
        return dict(early_write=early_write,early_close=early_close,first_read_hex=first,
                    second_command="poll" if first is None else "read",second_result=second,
                    same_slot_test=accepted)


def check():
    # Model checking event order only; each case uses a fresh descriptor.
    cases = [run(w,c,b"Hello!") for w in (False,True) for c in (False,True)]
    laws = {}
    for name,subset in (("same_slot", [r for r in cases if r["early_write"]==r["early_close"]]),
                        ("opposite_slot", [r for r in cases if r["early_write"]!=r["early_close"]]),
                        ("independent",cases)):
        laws[name] = dict(draws=len(subset),
                          early_writes=sum(r["early_write"] for r in subset),
                          early_closes=sum(r["early_close"] for r in subset),
                          accepts=sum(r["same_slot_test"] for r in subset))
    return dict(cases=cases,laws=laws)


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
