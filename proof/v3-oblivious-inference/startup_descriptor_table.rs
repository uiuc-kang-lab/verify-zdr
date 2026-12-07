//! Exact common rows from check_startup_descriptor.py.
use vstd::prelude::*;
verus! {
pub open spec fn row(i:nat)->(u16,u8,u8) {
    if i==0 { (322,8,1) } else
    if i==1 || i==2 || i==10 || i==11 || i==12 || i==50 || i==53 { (12,0,1) } else
    if i==3 { (158,0,1) } else
    if i==4 { (218,0,1) } else
    if i==5 { (273,0,1) } else
    if i==6 { (334,0,1) } else
    if i==7 || i==17 { (302,0,1) } else
    if i==8 { (267,0,1) } else
    if i==9 || i==54 { (318,0,1) } else
    if i==13 || i==25 { (10,0,1) } else
    if i==14 || i==41 { (7,0,1) } else
    if i==15 || i==22 || i==28 || i==29 || i==30 { (13,0,1) } else
    if i==16 { (257,4,1) } else
    if i==18 { (5,4,1) } else
    if i==19 { (0,4,1) } else
    if i==20 { (3,4,1) } else
    if i==21 { (204,0,1) } else
    if i==23 || i==26 { (131,0,1) } else
    if i==24 { (9,0,1) } else
    if i==27 { (186,0,1) } else
    if i==31 { (257,5,1) } else
    if i==32 { (332,5,1) } else
    if i==33 || i==34 { (0,5,1) } else
    if i==35 { (3,5,1) } else
    if i==36 { (41,7,1) } else
    if i==37 { (42,7,1) } else
    if i==38 || i==39 { (54,7,1) } else
    if i==40 || i==43 { (257,6,1) } else
    if i==42 { (3,6,1) } else
    if i==44 { (202,0,1) } else
    if i==45 || i==63 { (0,6,1) } else
    if i==46 || i==47 || i==64 || i==65 { (44,7,1) } else
    if i==48 || i==49 || i==66 || i==67 { (45,7,1) } else
    if i==51 { (257,9,0) } else
    if i==52 || i==55 || i==56 || i==57 || i==58 || i==59 || i==60 || i==61 || i==62 { (39,0,1) } else
    if i==68 || i==69 { (72,3,1) } else
    if i==70 { (332,3,1) } else
    if i==71 { (72,1,1) } else
    if i==72 { (0,1,2) } else
    { (65535,255,255) }
}
}
