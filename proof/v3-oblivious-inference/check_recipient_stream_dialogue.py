"""Bind nine ordinary one-skb frames to the native sender and recipient I/O sites."""
import argparse
import json
from pathlib import Path

from check_recipient_ack_io import check as ack
from check_recipient_ack_kernel import check as guest
from check_recipient_wait_runtime import Code
from check_recipient_completion_order import require


def check(origin, libc, kernel):
    counts = ack(origin,libc)
    limits = guest(kernel)
    c = Code(origin,[(0x1a7410,0x1a7dbb),(0x1a7dc0,0x1a87ab)])
    read, write = "1a9800", "1aa190"
    for length, put_len, put, get_len, get in [
        (32,0x1a7546,0x1a754e,0x1a7e59,0x1a7e61),
        (48,0x1a773e,0x1a774e,0x1a80a4,0x1a80ac),
        (48,0x1a824f,0x1a8257,0x1a7782,0x1a778a),
        (4505,0x1a7ad6,0x1a7ae3,0x1a8280,0x1a828b),
        (27,0x1a866f,0x1a867a,0x1a7b54,0x1a7b5e),
    ]:
        c.operands([(put_len,"mov",f"${length:#x},%edx"),(put,"call",write),
                    (get_len,"mov",f"${length:#x},%edx"),(get,"call",read)])
    # The offer and evidence each occupy two I/O calls on each endpoint.
    # The nonzero, bounded, big-endian prefix is the following call's size.
    c.operands([
        (0x1a7590,"mov","$0x40b0,%edx"),(0x1a759d,"call","1a7cf0"),
        (0x1a83e9,"mov","$0x4000,%edx"),(0x1a83f1,"call","1a7cf0"),
        (0x1a7cf8,"mov","%rdx,%r12"),(0x1a7d0e,"mov","$0x4,%edx"),(0x1a7d16,"call",read),
        (0x1a7d20,"mov","0x4(%rsp),%eax"),(0x1a7d24,"test","%eax,%eax"),
        (0x1a7d26,"mov","%eax,%r14d"),(0x1a7d29,"bswap","%r14d"),(0x1a7d2c,"setne","%al"),
        (0x1a7d2f,"cmp","%r14,%r12"),(0x1a7d32,"setae","%cl"),
        (0x1a7d35,"test","%cl,%al"),(0x1a7d37,"jne","1a7d56"),
        (0x1a7d78,"mov","%r14,%rdx"),(0x1a7d7b,"call",read),
        (0x1a8024,"lea","-0x1(%rcx),%rax"),(0x1a8028,"cmp","$0x40b0,%rax"),
        (0x1a802e,"jae","1a82ac"),(0x1a8034,"mov","%ecx,%eax"),(0x1a8036,"bswap","%eax"),
        (0x1a8038,"mov","%eax,0x2f0(%rsp)"),(0x1a803f,"lea","0x2f0(%rsp),%rsi"),
        (0x1a8047,"mov","%rcx,%rbx"),(0x1a804a,"mov","$0x4,%edx"),(0x1a8052,"call",write),
        (0x1a8068,"mov","%rbx,%rdx"),(0x1a806b,"call",write),
        (0x1a7af8,"call","1a8750"),(0x1a8750,"lea","-0x1(%rdx),%rax"),
        (0x1a8754,"cmp","$0x4000,%rax"),(0x1a875a,"jae","1a87a2"),
        (0x1a8768,"mov","%rdx,%rbx"),(0x1a876b,"mov","%edx,%eax"),(0x1a876d,"bswap","%eax"),
        (0x1a876f,"mov","%eax,0xc(%rsp)"),(0x1a8773,"lea","0xc(%rsp),%rsi"),
        (0x1a8778,"mov","$0x4,%edx"),(0x1a8780,"call",write),
        (0x1a8790,"mov","%rbx,%rdx"),(0x1a8793,"call",write),
    ])
    # Check completeness of both specialized protocol bodies and their two
    # out-of-line document helpers with respect to the socket I/O methods.
    actual = {pc for pc,(op,target) in c.rows.items() if op == "call" and target in (read,write)}
    require(actual == {0x1a754e,0x1a774e,0x1a778a,0x1a7ae3,0x1a7b5e,0x1a7d16,0x1a7d7b,
                       0x1a7e61,0x1a8052,0x1a806b,0x1a80ac,0x1a8257,0x1a828b,0x1a867a,
                       0x1a8780,0x1a8793}, "different direct socket call inventory")
    maxima = [32,4,0x40b0,48,48,4505,4,0x4000,27]
    minimum = 2*(max(maxima)+64)
    require(max(maxima) <= min(0x8ec0,(limits["initial_sndbuf"]>>1)-64),
            "an ordinary protocol frame spans multiple kernel chunks")
    require(counts["send"] == counts["recv"],"different method costs")
    cost = counts["send"]
    return dict(frame_maxima=maxima, required_sndbuf=minimum, calls_per_endpoint=len(maxima),
                endpoint_cost_at_constant_state={tag:len(maxima)*(cost["fixed"]+n)
                    for tag,n in cost["per_positive_return"].items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("origin","libc","kernel"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    print(json.dumps(check(args.origin,args.libc,args.kernel),sort_keys=True))
