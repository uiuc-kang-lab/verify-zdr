"""Expose completeness of the existing DER date readers using erased proofs."""


def stage(source, once, function, erase):
    time = function(source, "fn time(")
    complete = """
        forall|s:der::Tlv,d:Date| #[trigger] date_encoding(bytes@,s,d) && s.start==at ==>
            (result matches Some(t) && t.span==s && t.seconds==epoch(d)),"""
    time2 = once(time, "\n{", complete + """
{
    let ghost valid=exists|s:der::Tlv,d:Date| #[trigger] date_encoding(bytes@,s,d) && s.start==at;
    let ghost witness=choose|s:der::Tlv,d:Date| #[trigger] date_encoding(bytes@,s,d) && s.start==at;
    proof {
        if valid {
            let w=witness.0;
            digit_pair(bytes@,w.end as int-11,0);
            digit_pair(bytes@,w.end as int-11,2);
            digit_pair(bytes@,w.end as int-11,4);
            digit_pair(bytes@,w.end as int-11,6);
            digit_pair(bytes@,w.end as int-11,8);
        }
    }""")
    time2 = once(time2, "    let width=", """    proof {if valid {assert(t==witness.0);}}
    let width=""")
    time2 = once(time2, "        assert(date_encoding(bytes@,t,d));", """        assert(date_encoding(bytes@,t,d));
        assert forall|s:der::Tlv,x:Date| #[trigger] date_encoding(bytes@,s,x) && s.start==at
            implies t==s && d==x by {date_at_unique(bytes@,t,d,s,x);}
""")
    period = function(source, "pub fn validity_period(")
    period2 = once(period, "\n{", """
        forall|lo:u64,hi:u64| #[trigger] validity(bytes@,*v,lo,hi) ==> result==Some((lo,hi)),
{
    proof {
        if exists|lo:u64,hi:u64| validity(bytes@,*v,lo,hi) {
            let (lo,hi)=choose|lo:u64,hi:u64| validity(bytes@,*v,lo,hi);
            let (s,z,d,e)=choose|s:der::Tlv,z:der::Tlv,d:Date,e:Date|
                s.start==v.content && #[trigger] date_encoding(bytes@,s,d) && z.start==s.end
                && #[trigger] date_encoding(bytes@,z,e) && z.end==v.end
                && lo==epoch(d) && hi==epoch(e) && lo<=hi;
            assert(date_encoding(bytes@,s,d) && date_encoding(bytes@,z,e));
        }
    }""")
    for before, after in ((time, time2), (period, period2)):
        if erase(before.split("\n{", 1)[1]) != erase(after.split("\n{", 1)[1]):
            raise ValueError("date proof changed the executable reader")
    return once(once(source, time, time2), period, period2)
