"""Guard the one registered worker against the live roster and addressed socket before writing."""
from pathlib import Path

import stage_returned_socket_write as previous

HERE = Path(__file__).resolve().parent
APPS = previous.joined.APPS
BINDING = HERE / 'guarded_publish_boundary.rs.in'
CUSTODY = HERE / 'guarded_publish_custody.rs.in'
FLIGHT = HERE / 'guarded_publish_flight.rs.in'
REPORT = HERE / 'guarded_publish_result.rs.in'
JOIN = HERE / 'guarded_publish_app.rs.in'
INPUTS = (Path(__file__), BINDING, CUSTODY, FLIGHT, REPORT, JOIN)
CONTROLS = (
    ('unallocated_attempt', 'confined_boundary', 'effects.rs', 'effects::measured_prelude::owned', 'PendingSecond::allowed_socket',
     'roster.member(l.client) && l.attempt<roster.next', 'roster.member(l.client)'),
    ('wrong_slot_context', APPS[0], 'protected_enrollment.rs.in', None, 'Enrollments::publish_registered',
     'if slot>=self.rows.len() || self.rows[slot].0!=ctx || !matches!(self.rows[slot].1,Enrollment::Closed){return InstalledWrite::refused();}',
     'if slot>=self.rows.len() || !matches!(self.rows[slot].1,Enrollment::Closed){return InstalledWrite::refused();}'),
    ('force_registered', APPS[1], 'protected_enrollment.rs.in', None, 'Enrollments::publish_registered',
     'assert(installed);installed},None=>false', 'assert(installed);installed},None=>true'),
)

def before(path, anchor, template):
    path.write_text(previous.joined.once(path.read_text(), anchor, template.read_text() + '\n' + anchor))

def attach(entries):
    before(entries['confined_boundary'][0].with_name('effects.rs'), '    pub fn wire_bytes(&self)', BINDING)
    before(entries['run_custody'][0], '    pub fn registered_owner<', CUSTODY)
    for app in APPS:
        root = entries[app][0]
        with root.with_name('external_flights.rs').open('a') as f:
            f.write('\n' + FLIGHT.read_text())
        registry = root.with_name('protected_enrollment.rs.in')
        before(registry, '    /// A blocked handoff', JOIN)
        before(registry, 'pub enum Handoff', REPORT)

def native_adapter(source):
    old = '''            let body = pending.wire_bytes();
            let outcome = returned_socket_write::publish(&mut self.run.app, ctx, pending, &body, &mut MeasuredHost(host));
            return match outcome.worker {
                Some(ready) => self.run.install_flushed(slot, ctx, ready),
                None => false,
            };'''
    return previous.joined.once(source, old, '            return self.run.publish_registered(slot, ctx, pending, &mut MeasuredHost(host)).installed;')
