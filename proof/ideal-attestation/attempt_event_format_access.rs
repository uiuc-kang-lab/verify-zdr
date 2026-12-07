// Ordinary read-only reuse of the already checked numeric scheduler encoders.
verus! {
pub fn event_order(i:(Command,Action))->(o:Order) ensures o==order_form(i),order(o)==i,{order_row(i)}
pub fn event_call(c:Call)->(n:[u128;3]) ensures n==call_form(c),{[channel_id(c.channel),c.context as u128,c.session as u128]}
pub fn event_address(c:Call)->(n:[u128;4]) ensures n==address_form(pe::destination(c)),address(n)==pe::destination(c),{address_row(c)}
}
