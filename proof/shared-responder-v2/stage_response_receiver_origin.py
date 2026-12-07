"""Refine the existing private completion, sampled response and issued round on both arms."""


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError("different receiver source: " + before[:112])
    return source.replace(before, after)


def application(root):
    steps = root.with_name("application_steps.rs.in")
    src = steps.read_text()
    start = src.index("    pub fn progress(&mut self,socket")
    end = src.index("    pub fn returned(", start)
    block = src[start:end]
    old = "final(self).preserves_pending(old(self)),"
    block = replace_once(block, old, old + """
            response_cut_observer::registration(final(self).seats(),Some(socket))==
                response_cut_observer::registration(old(self).seats(),Some(socket)),""")
    src = src[:start] + block + src[end:]
    old = "&&& o.socket()==socket && o.home()==s.home()"
    src = replace_once(src, old, "&&& s.account() matches Account::Active(w) && w.order()==o\n                " + old)
    steps.write_text(src)
    cut = root.with_name("response_cut_observer.rs")
    src = cut.read_text()
    anchor = "pub open spec fn transferred("
    src = replace_once(src, anchor, """pub open spec fn registration<H:Checkpoint,P:PrivatePort<H>>(seats:Seq<Seat<P,H>>,poll:Option<usize>)
    ->Option<((usize,usize),nat)> {
    match poll {
        Some(s) if s<seats.len() && seats[s as int].account() is Active=>{
            let seat=seats[s as int];let o=seat.account()->Active_0.order();
            Some(((o.ep().attempt,o.ep().context),seat.home()))
        },
        _=>None,
    }
}

""" + anchor)
    old = "    pub open spec fn initial_header(self)->bool {"
    src = replace_once(src, old, """    pub open spec fn registered(self,at:Option<((usize,usize),nat)>)->bool {
        self.reply matches Some(r) ==> at==Some(((r.order().ep().attempt,r.order().ep().context),r.order().home()))
    }
""" + old)
    old = "&&& c.valid::<C>() && c.socket==socket"
    src = replace_once(src, old, "&&& c.registered(registration(old(app).seats(),private_socket))\n            " + old)
    old = "if t<before.len() { assert(middle[t as int].port()==before[t as int].port()); }"
    src = replace_once(src, old, old + """
            if t!=socket && t<before.len() { assert(middle[t as int]==before[t as int]); }
            assert(registration(middle,Some(t))==registration(before,Some(t)));""")
    old = "out.2@.valid::<C>() && out.2@.socket==socket"
    src = replace_once(src, old, "out.2@.registered(registration(old(app).seats(),private_socket)),\n        " + old)
    cut.write_text(src)


def handoff(path):
    src = path.read_text()
    for side, cutname, anchor in (
        ("committed", "r.cut()", "&&& r.valid::<C>() && r.before()==old(journal).rows()"),
        ("real", "c", "&&& final(journal).rows()==old(journal).rows().push(c) && c.valid::<C>()"),
    ):
        s = side + "::response_cut_observer::registration"
        src = replace_once(src, anchor, "&&& " + cutname + ".registered(" + s + "(old(app).seats(),private_socket))\n        " + anchor)
        old = f"let (bytes,delivered,Ghost({'cut' if side=='committed' else 'c'}))={side}::response_cut_observer::sample_into"
        check = """proof {
        if let Some(t)=private_socket {
            if t!=s && t<old(app).seats().len() {
                assert(app.seats()[t as int]==old(app).seats()[t as int]);
            }
            if t==s {
                assert(app.seats()[t as int].valid::<C>(app.log()));
                assert(old(app).seats()[t as int].valid::<C>(old(app).log()));
                assert(app.seats()[t as int].port()==old(app).seats()[t as int].port());
            }
        }
        assert(REG(app.seats(),private_socket)==REG(old(app).seats(),private_socket));
    }
    """.replace("REG", s)
        src = replace_once(src, old, check + old)
    path.write_text(src)


def observer(path):
    src = path.read_text()
    # The adapter uses the same pre-call registry projection certified by its sampler.
    original_projection = """    let registration=match poll {
        Some(s) if s<seats.len() && seats[s as int].account() is Active =>{
            let o=seats[s as int].account()->Active_0.order();
            Some(((o.ep().attempt,o.ep().context),seats[s as int].home()))
        },
        _=>None,
    };"""
    if src.count(original_projection) != 2:
        raise ValueError("different concrete private receiver registry")
    for side in ("real", "ideal"):
        src = src.replace(original_projection,
                          f"    let registration={side}::response_cut_observer::registration(seats,poll);", 1)
    old = "&&& self.receiver().poll==c.poll && self.data()==c.bytes && self.delivered()==c.reply.is_some()"
    if src.count(old) != 2:
        raise ValueError("different observer-side private recording")
    src = src.replace(old, old + "\n        &&& known(self.receiver(),left_delivery(c))", 1)
    pos = src.index("impl<K:ideal::Checkpoint> CommittedReturn")
    src = src[:pos] + replace_once(src[pos:], old, old + "\n        &&& known(self.receiver(),right_delivery(c))")
    anchor = "pub proof fn quiet<"
    proof = """// Each returned notification carries the registration that its arm held at entry.
// On the same poll the source registration can decode a delivered committed
// notification precisely when the two registered addresses and homes agree.
pub proof fn enrolled_returns<C:client::Primitives,H:real::Checkpoint,K:ideal::Checkpoint>(
    a:RealReturn<H>,b:CommittedReturn<K>,
)
    requires a.valid::<C>(),b.valid::<C>(),
    ensures aligned(a,b)==(a.receiver().poll==b.receiver().poll
        && (!b.delivered() || a.receiver().registration==b.receiver().registration)),
        a.receiver()==b.receiver() ==> aligned(a,b),
{
    match right_delivery(b.record().cut()) { Some(_)=>{},None=>{} }
}

"""
    src = replace_once(src, anchor, proof + anchor)
    old = "&&& e@.attached().is_some() ==> game::projected(l,lens(o))==s.lv()"
    src = replace_once(src, old, """&&& e@.attached().is_some()==(a.receiver().poll==b.receiver().poll &&
            (!b.delivered() || a.receiver().registration==b.receiver().registration))
        """ + old)
    old = "        first::<C,H,K,V<P>>(past,*a,*b,s);"
    src = replace_once(src, old, "        enrolled_returns::<C,H,K>(*a,*b);\n" + old)
    path.write_text(src)
