use reached_packet_application::sequential_budget::signed_caps;
fn main(){
    let cases=[
        (3,4,0,6,[0,0,0,0,0,0,0,3,1,4]),
        (10,8,2,0,[0,0,0,0,0,0,0,10,1,8]),
        (0,5,2,9,[0,0,0,0,0,0,0,1,1,1]),
        (2,5,3,4,[4,4,2,2,4,2,4,2,1,5]),
        (80,30,1,2,[2,2,2,2,2,2,2,80,1,30]),
        (7,0,3,9,[0,0,7,7,0,7,0,7,1,1]),
        (0,0,0,0,[0,0,0,0,0,0,0,1,1,1]),
        (u64::MAX,u64::MAX-1,1,1,[1,1,1,1,1,1,1,u64::MAX,1,u64::MAX-1]),
    ];
    for (e,c,k,r,expected) in cases {
        let counts=signed_caps(e,c,k,r);
        assert_eq!(counts,expected);
        println!("{} {} {} {} {:?}",e,c,k,r,counts);
    }
}
