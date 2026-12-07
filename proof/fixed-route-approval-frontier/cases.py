"""Offline source fixture and exact illustrative finite populations."""
from fractions import Fraction
import hashlib


def ordinary(root, here, work, verus, load):
    service = root / 'proof/transparent-issued-service'
    router = root / 'proof/fixed-route-issued-service'
    driver = load(service / 'runtime.py', 'frontier_snow_fixture')
    base = (service / 'vectors.rs').read_text()
    if base.count('fn main(){') != 1:
        raise ValueError('ordinary fixture changed')
    if base.count('struct Trace {wire:Vec<u8>,') != 1 or base.count('self.trace.borrow_mut().read+=n;') != 1:
        raise ValueError('ordinary receiver observation changed')
    base = base.replace('struct Trace {wire:Vec<u8>,', 'struct Trace {wire:Vec<u8>,delivered:Vec<u8>,')
    base = base.replace('self.trace.borrow_mut().read+=n;', 'self.trace.borrow_mut().delivered.extend_from_slice(&buf[..n]);self.trace.borrow_mut().read+=n;')
    source = (base.replace('fn main(){', 'fn main(){\n    route_cases(); deadline_cases(); paired_deadlines();') + '\n'
              + (router / 'vectors.rs').read_text() + '\n' + (here / 'vectors.rs').read_text())
    driver.HERE = work / 'templates'
    driver.HERE.mkdir()
    (driver.HERE / 'vectors.rs').write_text(source)
    inherited = driver.build(root, work / 'fixture', work / 'libconfined_boundary.rlib', verus)
    return dict(source_sha256=hashlib.sha256((work/'fixture/main.rs').read_bytes()).hexdigest(),
                repetitions=inherited['repeat_runs'], budget_coordinates_refused_before_io=8,
                paired_funded_scenarios=['matched ordinary peer','short receipt','public stop before first','issuer refusal'],
                paired_views=['actual complete read bytes','actual written bytes','ordered public phase decisions','read counts, frames and outcome','remaining eight budgets'],
                known_owner=3, wait_budget_after=[3]*8, funded_forward_budget_after=[1]*8,
                charged_refusal_input_bytes=36, absent_service_input_bytes=0,
                refused_or_absent_handler_calls=0, empty_offer_approved=False,
                live_attestations=0, external_connections=0)


def examples():
    # The event names are the disjoint classes in route_gap::reason.
    def example(real, total, contact=0, archived=0, unmatched=0, verification=0):
        prices = [contact, archived, unmatched, verification]
        if min(prices)<0 or sum(prices)>total:
            raise ValueError('invalid hypothetical mass')
        upper = Fraction(sum(prices), total)
        return dict(real_floor=str(real), ideal_denominator=total, disjoint_tickets=prices,
                    ideal_upper=str(upper), public_gap_floor=str(max(Fraction(),real-upper)))
    cases = {
        'empty_resource_and_clean_fallback': example(Fraction(3,5), 11),
        'provisioned_but_deadline_passed': example(Fraction(3,5), 11, archived=1),
        'mixture_without_independence': example(Fraction(3,5), 11, contact=2, archived=1, unmatched=1),
        'no_positive_lower_bound': example(Fraction(1,4), 11, contact=2, verification=1),
    }
    assert [r['public_gap_floor'] for r in cases.values()]==['3/5','28/55','13/55','0']
    return cases


SCOPE = {
    'configured_endpoints':1,
    'operation':'route_deadline::Fixed::step -> dispatch -> fixed_route::Route::step -> Port::relay -> transparent_driver::run',
    'scope_of_stock_tester':'bounded environment own pre-submit test, exact ordinary setup::test_offer -> client::approve under its fixed policy and provider',
    'budget_order':['joint A/Z steps','epochs','client attempts','delivered bytes','hash/KDF','DH','AEAD','signature verifications'],
    'budget_condition':'public price must upper bound every affected participant and nested operation before contact; identical prices alone do not establish genuine cost or timing',
    'shadow_theorem':'route_shadow::Experiment::first_contact',
    'positive_theorem':'route_common::Experiment::same_run',
    'observer_theorem':'route_gap::Experiment::public_approval_gap',
    'freshness_theorem':'route_archive::Experiment::calibrated',
    'same_responder_theorem':'route_deadline::approved_same_key',
    'positive_conditions':['same lawful preconfigured occupied slot and same account in both experiments',
        'same pre-contact public driver and functionality including released observations and private deliveries on coupled coins',
        'at the one reached activation the full public row, private deliveries and continuation state agree',
        'actual readiness, participant scheduling, partial I/O and resource costs represented at the chosen round boundary'],
    'negative_conditions':['separately justified real approval floor',
        'exhaustive ideal population for the candidate and faithful released stock decision, nonce, bytes, policy and clock',
        'availability, pre-challenge archive, signature/coverage exceptions and unassociated fallback tickets bounded',
        'for a universal exclusion the ideal upper bound must cover every admitted simulator for the same bounded observer and adversary'],
    'unfunded_call_executes':False, 'exhausted_controller_can_resume':False, 'shared_service_granted_by_v1':False,
    'postchallenge_issuer_oracle_added':False, 'full_live_joint_law_derived':False,
    'unconditional_impossibility':False, 'deployment_probability':None,
}
