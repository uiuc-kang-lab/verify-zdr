"""Bind every notification startup PC visit to its enrolled ordinal."""
from pathlib import Path

from check_child_start_table import site_lines

TABLE=Path(__file__).with_name("notification_start_table.rs")
PINS={
    "disabled": (3262,"6192a18f445f37f62adff6c0feca65138e5a942502a4722b9e3e862581ca00fe"),
    "registered": (3291,"4cf7a73cd4ee964a501f034417ad414991d8c243da8721d9af55bcc4d392e2c6"),
}


def render(traces):
    lines=site_lines(traces,PINS,"check_notification_start_table.py")
    lines+=["pub proof fn boundaries(r:bool)",
            "    ensures sites(r,0xdb3aa0)==seq![1int],",
            "        sites(r,0xa73f00)==seq![if r {2459int} else {2430int}],",
            "        sites(r,0xa83f40)==seq![if r {2949int} else {2920int}],",
            "        sites(r,0xa7eea0)==seq![if r {3210int} else {3181int}],",
            "        sites(r,0xa838b0)==seq![if r {3219int} else {3190int}],",
            "        sites(r,0xdb8e8c)==seq![if r {3291int} else {3262int}],","{}","}",""]
    return "\n".join(lines)


def validate(traces):
    if render(traces)!=TABLE.read_text():
        raise ValueError("different notification startup proof table")
