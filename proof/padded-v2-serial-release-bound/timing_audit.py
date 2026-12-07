"""Audit a signed bracket assignment for the original selected ticket tables."""
FORMAT = "fv-zdr/padded-v2-timing-assignment/v1"
STATEMENT = "fv-zdr/padded-v2-original-ticket-timing/v1"
OCCURRENCE_FORMAT = "fv-zdr/padded-v2-timing-assignment/v2"
OCCURRENCE_STATEMENT = "fv-zdr/padded-v2-original-ticket-timing/v2"
SAMPLE_FIELDS = ("clock_sha256", "observation_sha256", "sample_ns", "earliest_ns", "latest_ns",
                 "returned_ns", "pending_reply_sha256", "done_reply_sha256")


def action_key(pricing, branch, index, action, *, occurrences=False):
    domain = OCCURRENCE_STATEMENT if occurrences else STATEMENT
    return pricing.digest(pricing.canonical([domain, branch, index, action]))


def load(selection, expected, pricing, read_signed):
    pricing.fields(selection, ("format", "statement_sha256", "signature_sha256", "observer_key_sha256",
                               "source_sha256"), "timing qualification selection")
    if selection["format"] not in (FORMAT, OCCURRENCE_FORMAT):
        raise ValueError("unexpected timing qualification selection")
    occurrences = selection["format"] == OCCURRENCE_FORMAT
    roles = {f"original_timing.{field}": selection[field] for field in selection if field != "format"}
    for role, pin in roles.items():
        pricing.hash_pin(pin, role)
    body = read_signed(selection)
    pricing.fields(body, ("format", "context", "source_sha256", "actions"), "signed timing assignment")
    statement = OCCURRENCE_STATEMENT if occurrences else STATEMENT
    if (body["format"] != statement or pricing.canonical(body["context"]) != pricing.canonical(expected)
            or body["source_sha256"] != selection["source_sha256"] or type(body["actions"]) is not dict):
        raise ValueError("signed timing assignment belongs to a different experiment or source")
    for pin, assignment in body["actions"].items():
        pricing.hash_pin(pin, "signed branch action timing scope")
        pricing.fields(assignment, ("left", "right"), "signed ticket columns")
    return body["actions"], roles


def nano(pricing, value, field):
    value = pricing.natural(value, field)
    if value > 2**64 - 1:
        raise ValueError(f"{field} exceeds the original clock range")
    return value


def definite(pricing, sample, reply, roles, native):
    fields = SAMPLE_FIELDS
    if type(sample) is dict and "native_return_sha256" in sample:
        fields += ("native_return_sha256",)
    pricing.fields(sample, fields, "original ticket clock sample")
    for field in ("clock_sha256", "observation_sha256", "pending_reply_sha256", "done_reply_sha256"):
        pin = sample[field]
        if pin is not None or field in ("clock_sha256", "observation_sha256"):
            pricing.hash_pin(pin, field)
            roles[f"original_timing.{field}.{pin}"] = pin
    now, lo = (nano(pricing, sample[key], key) for key in ("sample_ns", "earliest_ns"))
    hi, returned = (None if sample[key] is None else nano(pricing, sample[key], key)
                    for key in ("latest_ns", "returned_ns"))
    if (returned is not None and returned < lo) or (hi is not None and (returned is None or returned > hi)):
        raise ValueError("clock bracket disagrees with the original return")
    if "native_return_sha256" in sample:
        native(sample, reply, roles)
    if hi is not None and hi <= now:
        return sample["done_reply_sha256"] == reply
    if now < lo:
        return sample["pending_reply_sha256"] == reply
    return False


def classified(pricing, assignment, data, roles, native):
    for side in ("left", "right"):
        rows = data[side]
        samples = [None] * len(rows) if assignment is None else assignment[side]
        if type(samples) is not list or len(samples) != len(rows):
            raise ValueError("signed timing column differs from its original ordered table")
        for index, (ticket, sample) in enumerate(zip(rows, samples, strict=True)):
            reply = ticket["reply_sha256"]
            if sample is not None and (not ticket["weight"] or reply is None):
                raise ValueError("signed sample needs a positive original complete reply")
            if ticket["weight"] and reply is not None:
                ready = sample is not None and definite(pricing, sample, reply, roles, native)
                yield side, index, reply, ready


def uncertified(pricing, assignment, data, roles, native):
    return {reply for _, _, reply, ready in classified(pricing, assignment, data, roles, native) if not ready}


def certified_indices(pricing, assignment, data, roles, native):
    certified = {"left": set(), "right": set()}
    for side, index, _, ready in classified(pricing, assignment, data, roles, native):
        if ready:
            certified[side].add(index)
    return certified
