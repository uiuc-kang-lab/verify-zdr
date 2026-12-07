"""Verify the V3 ticket against the inherited ideal addressed poll."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def reject_mutations(lib, flags, article, method, changes, expected="postcondition not satisfied", module=None):
    source = article.read_text()
    for old, new in changes:
        if source.count(old) != 1:
            raise ValueError(f"unexpected mutation site in {article.name}")
        article.write_text(source.replace(old, new))
        bad = subprocess.run([*flags, "--verify-only-module", module or article.stem,
                              "--verify-function", method, lib], cwd=lib.parent,
                             capture_output=True, text=True)
        if bad.returncode != 1 or f"error: {expected}" not in bad.stderr:
            raise ValueError(f"{method} control failed: {bad.stderr}")
    article.write_text(source)
    print(f"{method}: {len(changes)} controls rejected")


def reject_callback_mutations(lib, flags):
    case = lib.parent / "recipient_callback_count.rs"
    reject_mutations(lib, flags, case, "complete", (
        ("ARITHMETIC:u64=27_830","ARITHMETIC:u64=27_829"),
        ("OVERLENGTH_OUTER:u64=67","OVERLENGTH_OUTER:u64=64"),
    ), module="instruction_count_game::callback")
    reject_mutations(lib, flags, case, "consecutive", (
        ("(offset(v.fixture,v.end)-offset(v.fixture,v.begin)) as nat",
         "1+(offset(v.fixture,v.end)-offset(v.fixture,v.begin)) as nat"),
    ), module="instruction_count_game::callback")
    game = lib.parent / "instruction_count_game.rs"
    reject_mutations(lib, flags, game, "observed_count", (
        ("+callback::cost(actual.callback)+","+"),
    ))
    reject_mutations(lib, flags, game, "round", (
        ("&&& actual.charge.callback==planned.callback","&&& true"),
    ))
    epoch = lib.parent / "retired_epoch.rs"
    reject_mutations(lib, flags, epoch, "observed", (
        ("game::callback::cost(c.callback)==amount(reg,r,Some(Component::RecipientCallback))","true"),
    ))
    reject_mutations(lib, flags, epoch, "callback_is_included", (
        ("==> reg(r[i].task) is Recipient","==> true"),
    ))


def reject_copy_retirement_mutations(lib, flags):
    path = lib.parent / "entry_copy_window.rs"
    module = "retired_epoch::copies"
    reject_mutations(lib, flags, path, "split", (
        ("if selected(reg,x,t) {pre+tag", "if x.component is AuthenticatedEntry {pre+tag"),
    ), module=module)
    reject_mutations(lib, flags, path, "observed_copy", (
        ("base<subtotal<=base+table::pcs(imp,second).len()",
         "base+1<subtotal<=base+table::pcs(imp,second).len()"),
    ), module=module)


def reject_descriptor_mutations(lib, flags):
    mod = "startup_descriptor"
    # Both mutations must break the induction before or at the pending read.
    reject_mutations(lib, flags, lib.parent / "startup_descriptor_table.rs", "prefix", (
        ("if i==71 { (72,1,1) }", "if i==71 { (72,3,1) }"),
        ("if i==72 { (0,1,2) }", "if i==72 { (0,1,1) }"),
    ), module=mod, expected="assertion failed")


def reject_genuine_mutations(lib, flags):
    epoch = lib.parent / "retired_epoch.rs"
    reject_mutations(lib, flags, epoch, "counted_pcs", (
        ("row.len()==x.n", "row.len()<=x.n"),
    ), expected="postcondition not satisfied")
    reject_mutations(lib, flags, epoch, "client_site", (
        ("game::genuine::address(pc,x.helper_return)==(x.component is GenuineRequest)",
         "(x.component is GenuineRequest) ==> game::genuine::address(pc,x.helper_return)"),
    ))
    reject_mutations(lib, flags, epoch, "incomplete_record_wipe", (
        ("game::genuine::reader_drop(pc,x.helper_return) ==> x.component is Tokenizer", "true"),
    ))
    reject_mutations(lib, flags, epoch, "same_caller_prefix", (
        ("caller_pcs(reg,v.runs,t.pcs)==game::genuine::expected(w)",
         "caller_pcs(reg,v.runs,t.pcs).len()==game::genuine::expected(w).len()"),
    ))
    reject_mutations(lib, flags, lib.parent / "genuine_pc_table.rs", "locate", (
        ("site==0xa7964b { Some(1154)", "site==0xa7964b { Some(1155)"),
    ), module="instruction_count_game::genuine::table")
    reject_mutations(lib, flags, epoch, "caller_at_observed_site", (
        ("caller_pcs(reg,v.runs,v.client.unwrap().pcs).last()==site", "true"),
    ), expected="precondition not satisfied")
    game = lib.parent / "instruction_count_game.rs"
    reject_mutations(lib, flags, game, "round", (
        ("&&& actual.charge.genuine==planned.genuine", "&&& true"),
    ))


def reject_entry_mutations(lib, flags):
    entry = lib.parent / "authenticated_entry.rs"
    reject_mutations(lib, flags, entry, "extent", (
        ("139+14*d", "139+13*d"),
    ), module="instruction_count_game::entry")
    epoch = lib.parent / "retired_epoch.rs"
    reject_mutations(lib, flags, epoch, "dispatch_to_caller", (
        ("&&& ordered_runs(reg,v.runs)", "&&& true"),
    ), expected="precondition not satisfied")
    reject_mutations(lib, flags, epoch, "authenticated_input_boundary", (
        ("game::entry::total(e.input)+if returned {152nat} else {92nat}",
         "game::entry::total(e.input)+if returned {151nat} else {91nat}"),
    ))
    game = lib.parent / "instruction_count_game.rs"
    reject_mutations(lib, flags, game, "round", (
        ("&&& actual.charge.entry==planned.entry", "&&& true"),
    ))


def reject_wipe_mutations(lib, flags):
    window = lib.parent / "genuine_window.rs"
    reject_mutations(lib, flags, window, "counter_value", (
        ("if (d-1)%7==4", "if (d-1)%7==5"),
    ), module="instruction_count_game::genuine")
    epoch = lib.parent / "retired_epoch.rs"
    reject_mutations(lib, flags, epoch, "before_wipe_instruction", (
        ("==game::genuine::table::wipe_head(second)+phase+7*", "==1+game::genuine::table::wipe_head(second)+phase+7*"),
    ))


def reject_eof_mutations(lib, flags):
    epoch = lib.parent / "retired_epoch.rs"
    reject_mutations(lib, flags, epoch, "completed_eof", (
        ("if wait_error {2096nat} else {2085nat}", "if wait_error {2085nat} else {2096nat}"),
        ("(read.len()-1)*61", "(read.len()-1)*60"),
    ))
    eof = lib.parent / "genuine_eof_table.rs"
    reject_mutations(lib, flags, eof, "before_read", (
        ("if 0<=i<35 {super::table::pc(i)}", "if 0<=i<34 {super::table::pc(i)}"),
    ), module="instruction_count_game::genuine::eof_table")


def reject_guest_scope_mutations(lib, flags):
    article = lib.parent / "two_guest_retirement.rs"
    reject_mutations(lib, flags, article, "all_guest_tasks", (
        ("GuestRole::Adapter=>epoch::Role::Adapter", "GuestRole::Adapter=>epoch::Role::External"),
    ))
    reject_mutations(lib, flags, article, "fork_inherits", (
        ("{host_member(host,h,p)} else {None}", "{Some(false)} else {None}"),
    ))
    reject_mutations(lib, flags, article, "whole_cut", (
        ("Some(false)=>Some(n),None=>None", "Some(false)=>Some(n),None=>Some(n)"),
        ("Some(true)=>Some(n+x.n)", "Some(true)=>Some(n)"),
    ))
    reject_mutations(lib, flags, article, "round", (
        ("physical(d,h,v.runs)==Some(game::public_cost(z.profile,plan))", "physical(d,h,v.runs).is_some()"),
    ), expected="precondition not satisfied")


def reject_counter_mutations(lib, flags):
    runpy.run_path(str(HERE / "stage_worker_open.py"))["control"](lib,flags,reject_mutations)
    reject_mutations(lib, flags, lib.parent / "stack_send_window.rs", "cut",
                     (("Phase::First=>15301,","Phase::First=>15302,"),),
                     module="retired_epoch::checkpoint::birth::notification::wait::release::worker::inline_buffer::send")
    reject_mutations(lib, flags, lib.parent / "stack_response_window.rs", "observed",
                     (("projected.last()==0xa7189e ==> n==132","projected.last()==0xa7189e ==> n==131"),),
                     module="retired_epoch::checkpoint::birth::notification::wait::release::worker::inline_buffer")
    reject_mutations(lib, flags, lib.parent / "worker_response_window.rs", "physical",
                     (("if m {6949} else {6935}", "if m {6950} else {6935}"),),
                     module="retired_epoch::checkpoint::birth::notification::wait::release::worker::response")
    reject_mutations(lib, flags, lib.parent / "worker_publication_window.rs", "observed",
                     (("k.timer is Some ==> selected(reg,after,p)==table::after::pcs()", "true"),),
                     module="retired_epoch::checkpoint::birth::notification::wait::release::worker")
    reject_mutations(lib, flags, lib.parent / "worker_altstack_window.rs", "observed",
                     (("12_430_528_245+n", "12_430_528_246+n"),),
                     module="retired_epoch::checkpoint::birth::altstack")
    reject_mutations(lib, flags, lib.parent / "worker_transport_window.rs", "observed",
                     (("n==17463 || n==18452", "n==17464 || n==18452"),),
                     module="retired_epoch::checkpoint::birth::altstack::transport")
    reject_mutations(lib, flags, lib.parent / "client_service_floor.rs", "separate",
                     (("p!=h && p!=c.birth.creator","p!=h"),),
                     module="host_counter_partition::service_floor::client")
    reject_mutations(lib, flags, lib.parent / "client_service_floor.rs", "client",
                     (("12_430_566_128nat","12_430_566_129nat"),),
                     module="host_counter_partition::service_floor::client")
    reject_mutations(lib, flags, lib.parent / "relay_wire_release.rs", "capture",
                     (("seq![seen[i]]))+", "seq![0u8]))+"),),
                     expected="assertion failed",module="retirement_calendar::raw::host::wire::relays")
    cleanup=lib.parent / "wire_cleanup.rs"
    cleanup_module="retirement_calendar::raw::host::wire::cleanup"
    reject_mutations(lib, flags, cleanup, "row",
                     (("before+x.retired,x.ready","before,x.ready"),),module=cleanup_module)
    reject_mutations(lib, flags, cleanup, "conditional",
                     (("real_bad:(x.2+f.2)*n","real_bad:x.2*n"),),module=cleanup_module)
    seeded=lib.parent / "seeded_wire_count.rs"
    reject_mutations(lib, flags, seeded, "conditional",
                     (("let loss=v.wire+v.real_bad+v.ideal_bad;", "let loss=v.wire+v.ideal_bad;"),),
                     module="retirement_calendar::raw::host::wire::seeded")
    reconstruction=lib.parent / "wire_count_reconstruction.rs"
    module="retirement_calendar::raw::host::wire::reconstruction"
    joined_counts=lib.parent / "joined_count_reconstruction.rs"
    reject_mutations(lib, flags, joined_counts, "increment",
                     (("c.begin==a.end && c.end==b.end","c.end==b.end"),),
                     expected="assertion failed",module=module+"::joined_counts")
    reject_mutations(lib, flags, joined_counts, "host_sum",
                     (("if pmu::task(t,r)==n","if true"),),module=module+"::joined_counts")
    reject_mutations(lib, flags, joined_counts, "comparison",
                     (("eps+missing(r,rc,rw,price,env,host,l,rl)*n+","eps+"),),module=module+"::joined_counts")
    outside=lib.parent / "joined_residual_budget.rs"
    reject_mutations(lib, flags, outside, "partition",
                     (("if cut::selected(inv,x) || x.n==0 {pre}","if x.task==inv.task || x.n==0 {pre}"),),
                     expected="assertion failed",module=module+"::joined_counts::outside")
    reject_mutations(lib, flags, outside, "pure",
                     (("r[i].n==0 || cut::selected(inv,r[i])\n}","r[i].n==0 || r[i].task==inv.task\n}"),),
                     expected="precondition not satisfied",module=module+"::joined_counts::outside")
    joint_isa=lib.parent / "joint_isa_grants.rs"
    reject_mutations(lib, flags, joint_isa, "earliest",
                     (("if a<dt || b<ds {None}","if a<dt || b<ds {Some(1)}"),),module=module+"::joint_isa")
    reject_mutations(lib, flags, joint_isa, "matched_cut",
                     (("a.len()<=b.len() && a==b.take(a.len() as int)","a.len()<=b.len()"),),
                     module=module+"::joint_isa")
    reject_mutations(lib, flags, reconstruction, "realize",
                     (("inc(s,cmd.0,a,t[0])==step(l.local,a,bare(p)).1","true"),),
                     expected="assertion failed",module=module)
    reject_mutations(lib, flags, reconstruction, "round",
                     (("host(s.1,a,next.1)","host(s.1,a,p)"),),module=module)
    reject_mutations(lib, flags, lib.parent / "wire_host_retirement.rs", "marginals",
                     (("n(true,false)==2", "n(true,false)==1"),),
                     module="retirement_calendar::raw::host::wire")
    reject_mutations(lib, flags, lib.parent / "service_generation_grants.rs", "adaptive",
                     (("closed(p,r) && funded(p,r,at,q) && other(p,r)==res(h)",
                       "closed(p,r) && funded(p,r,at,q)"),),
                     expected="precondition not satisfied", module="host_counter_partition::service_floor::residual::grants")
    reject_mutations(lib, flags, lib.parent / "generation_residual.rs", "partial_control",
                     (("==1+worker::child_position(at,0)", "==worker::child_position(at,0)"),),
                     module="host_counter_partition::service_floor::residual")
    reject_mutations(lib, flags, lib.parent / "service_model_floor.rs", "after_join",
                     (("let model=if worker::calls_generate(c) {GENERATE as nat} else {0}",
                       "let model=GENERATE as nat"),),module="host_counter_partition::service_floor::model")
    reject_mutations(lib, flags, lib.parent / "service_model_floor.rs", "measured",
                     (("pub const GENERATE:u64=2_015_148_178_841;","pub const GENERATE:u64=2_015_148_179_841;"),),
                     module="host_counter_partition::service_floor::model")
    reject_mutations(lib,flags,lib.parent / "joined_wire_stops.rs","marker",
                     (("s.events[sign as int-1]==Event::Sign","true"),),
                     expected="assertion failed",module="host_counter_partition::wire_stops")
    stopped=lib.parent / "joined_stopped_retirement.rs"
    reject_mutations(lib,flags,stopped,"service",
                     (("joined::rows(o.slots,o.events.len())==c.runs.subrange(c.begin,c.end)","true"),),
                     module="host_counter_partition::stopped")
    reject_mutations(lib,flags,stopped,"adaptive",
                     (("grants::other(provider(o),window(o,n))==rest(h)","true"),),
                     expected="precondition not satisfied",module="host_counter_partition::stopped")
    joined=lib.parent / "joined_physical_receipt.rs"
    reject_mutations(lib,flags,joined,"prefix",
                     (("inv.task.domain==c.d.service && a.len()==e.len()","a.len()==e.len()"),),
                     module="host_counter_partition::joined")
    reject_mutations(lib,flags,joined,"physical_receipt",
                     (("rows(a,a.len())==c.runs.subrange(c.begin,c.end)","true"),),
                     module="host_counter_partition::joined")
    reject_mutations(lib, flags, lib.parent / "service_exchange_floor.rs", "service",
                     (("pub const FLOOR:u64=45026;", "pub const FLOOR:u64=45027;"),),
                     module="host_counter_partition::service_floor")
    reject_mutations(lib, flags, lib.parent / "receipt_wire_bounds.rs", "receipt",
                     (("low<=p.unwrap()<=q.unwrap()<=high","low==p.unwrap() && q.unwrap()==high"),),
                     module="host_counter_partition::receipt_wire")
    reject_mutations(lib, flags, lib.parent / "receipt_wire_bounds.rs", "sender_residual",
                     (("residual<=(hi-low) as nat","residual<=(hi-low-1) as nat"),),
                     module="host_counter_partition::receipt_wire")
    reject_mutations(lib, flags, lib.parent / "receipt_wire_bounds.rs", "provider_residual",
                     (("rest<=(hi-min) as nat","rest<=(hi-min-1) as nat"),),
                     module="host_counter_partition::receipt_wire")
    reject_mutations(lib, flags, lib.parent / "receipt_wire_bounds.rs", "wire_release_residual",
                     (("rest<=(hi-(base+948)) as nat","rest<=(hi-(base+949)) as nat"),),
                     module="host_counter_partition::receipt_wire")
    reject_mutations(lib, flags, lib.parent / "signed_receipt_order.rs", "byte_cuts",
                     (("e.issued<=header<upper,", "header<upper,"),),
                     module="receipt_time_profile::signed")
    reject_mutations(lib, flags, lib.parent / "signed_receipt_order.rs", "at_cut",
                     (("k<=e.request_open ==> k<e.copy", "k<=e.request_open ==> k<e.copy && e.child_exit<e.origin_ack"),),
                     module="receipt_time_profile::signed")
    reject_mutations(lib, flags, lib.parent / "notification_receipt.rs", "joined",
                     (("&&& k.send is None ==> s==113", "&&& k.send==Some(1)"),),
                     module="retired_epoch::checkpoint::birth::notification::wait::release::receipt")
    reject_mutations(lib, flags, lib.parent / "private_notice_window.rs", "physical",
                     (("35209+rest(stage,k.parent)<=domain", "35210+rest(stage,k.parent)<=domain"),),
                     module="host_counter_partition::guest_floor::private::notice")
    reject_mutations(lib, flags, lib.parent / "client_receipt_floor.rs", "copy",
                     (("else {8516nat}","else {8517nat}"),),expected="assertion failed",
                     module="host_counter_partition::service_floor::client::receipt")
    reject_mutations(lib, flags, lib.parent / "private_origin_floor.rs", "recipient",
                     (("pub const FLOOR:u64=34953;","pub const FLOOR:u64=34954;"),),
                     module="host_counter_partition::guest_floor::private")
    reject_mutations(lib, flags, lib.parent / "guest_exchange_floor.rs", "recipient",
                     (("pub const ADMITTED:u64=34999;", "pub const ADMITTED:u64=35000;"),),
                     module="host_counter_partition::guest_floor")
    reject_mutations(lib, flags, lib.parent / "public_bootstrap.rs", "selector_loss",
                     (("else {(d-q) as nat}", "else {0nat}"),),
                     expected="assertion failed", module="retirement_calendar::raw::host::measured::bootstrap")
    reject_mutations(lib, flags, lib.parent / "public_bootstrap.rs", "fresh_opening",
                     ((".push(((x,Some(true)),w))", ".push(((x,Some(false)),w))"),),
                     module="retirement_calendar::raw::host::measured::bootstrap")
    reject_mutations(lib, flags, lib.parent / "public_bootstrap.rs", "residual",
                     (("raw.0.0+p.retired+prior+now", "raw.0.0+p.retired+prior"),),
                     module="retirement_calendar::raw::host::measured::bootstrap")
    reject_mutations(lib, flags, lib.parent / "stopped_host_work.rs", "advantage",
                     (("actual<=ideal+failed","actual<=ideal"),),
                     module="retirement_calendar::raw::host::measured")
    reject_mutations(lib, flags, lib.parent / "public_host_retirement.rs", "physical",
                     (("Some(t)=>Some(t+work)", "Some(t)=>Some(t)"),),
                     module="retirement_calendar::raw::host")
    reject_mutations(lib, flags, lib.parent / "private_fixed_relay.rs", "unit",
                     (("&& n<=1 && off+n<=buf.len()","&& n<=2 && off+n<=buf.len()"),),
                     expected="assertion failed",module="host_counter_partition::submission")
    reject_mutations(lib, flags, lib.parent / "physical_stop_stream.rs", "prefix",
                     (("Some(x.opening+price)","Some(price)"),),
                     module="retirement_calendar::raw::stream")
    reject_mutations(lib, flags, lib.parent / "serial_service_proxy.rs", "service",
                     (("==2632+2*offer","==2631+2*offer"),),
                     module="host_counter_partition::submission::inner")
    reject_mutations(lib, flags, lib.parent / "serial_service_proxy.rs", "native_session",
                     (("==53230+40*offer","==53229+40*offer"),),
                     module="host_counter_partition::submission::inner")
    reject_mutations(lib, flags, lib.parent / "serial_service_proxy.rs", "outer_session",
                     (("40*offer+if marked {60int}", "40*offer+if marked {30int}"),),
                     module="host_counter_partition::submission::inner")
    reject_mutations(lib, flags, lib.parent / "serial_service_proxy.rs", "outer_receipt",
                     (("12597+40*offer", "12596+40*offer"),),
                     module="host_counter_partition::submission::inner")
    reject_mutations(lib, flags, lib.parent / "serial_service_proxy.rs", "late_outer_receipt",
                     (("60-count(opening)==666050", "60-count(opening)==666049"),),
                     module="host_counter_partition::submission::inner")
    reject_mutations(lib, flags, lib.parent / "host_sweep_history.rs", "matched",
                     (("needed(a,b)<=span(b)", "needed(a,b)+1<=span(b)"),),
                     module="host_counter_partition::sweeps::history")
    reject_mutations(lib, flags, lib.parent / "host_sweep_bounds.rs", "one",
                     (("b.early.n-a.late.n", "b.early.n-a.early.n"),),
                     module="host_counter_partition::sweeps")
    reject_mutations(lib, flags, lib.parent / "host_exchange_window.rs", "exchange",
                     (("Placement::Inside=>absent(t,p.before) && absent(t,p.after)",
                       "Placement::Inside=>absent(t,p.after)"),),
                     expected="precondition not satisfied", module="host_counter_partition::exchange")
    reject_mutations(lib, flags, lib.parent / "host_counter_prefix.rs", "envelope", (
        ("Phase::NotStarted=>value==0", "Phase::NotStarted=>true"),
        ("Phase::Stopped=>value==x.retired", "Phase::Stopped=>a(x.task)<=x.retired"),
    ))
    article = lib.parent / "host_counter_partition.rs"
    reject_mutations(lib, flags, article, "terminal", (
        ("sum(s)+domain(d.service,r)+domain(d.recipient,r)", "sum(s)+domain(d.service,r)"),
    ))
    reject_mutations(lib, flags, article, "append", (
        ("requires ts.no_duplicates()", "requires true"),
    ), expected="assertion failed")
    reject_mutations(lib, flags, article, "subtotal", (
        ("(#[trigger] s[i]).retired as nat==task(s[i].task,r)", "(#[trigger] s[i]).retired as nat>=task(s[i].task,r)"),
    ))


def check(exports=None, transport_boundary=False, canonical_client=False, shared_record=False, uniform_source=None, uniform_exchange=False, uniform_decode=False, allocation_free_withheld=False, common_refusal=False, relay_packet=False):
    if relay_packet and not uniform_exchange:
        raise ValueError("the nested relay-packet proof imports the uniform-exchange retirement game")
    if (allocation_free_withheld or common_refusal) and not uniform_decode:
        raise ValueError("allocation-free withholding requires the post-cutoff decoder")
    if uniform_decode and not uniform_exchange:
        raise ValueError("the post-cutoff decoder requires the uniform refusal exchange")
    if uniform_exchange and uniform_source is None:
        raise ValueError("the refusal exchange requires its staged candidate source")
    if uniform_source is not None and not shared_record:
        raise ValueError("the candidate unpacker requires the shared record proof")
    if shared_record and not canonical_client:
        raise ValueError("shared record preparation requires the canonical client")
    if canonical_client and not transport_boundary:
        raise ValueError("canonical client composition requires the transport boundary")
    if transport_boundary and exports is None:
        raise ValueError("transport composition requires the staged boundary export")
    add_game = runpy.run_path(str(HERE.parent / "padded-private-return/check.py"))["add_game"]
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "lib.rs"
        lib.write_text("")
        add_game(lib)
        # V2 pins its original module. V3 also needs its public prefix lemma.
        v2_joint = HERE.parent / "ideal-attestation/joint_environment.rs"
        staged = lib.read_text()
        if staged.count(str(v2_joint)) != 1:
            raise ValueError("unexpected joint environment in the staged game")
        lib.write_text(staged.replace(str(v2_joint), str(HERE / "joint_environment.rs")))
        article = Path(tmp) / "addressed_delivery.rs"
        shutil.copyfile(HERE / article.name, article)
        checkpoint_queue = Path(tmp) / "checkpoint_queue.rs"
        shutil.copyfile(HERE / checkpoint_queue.name, checkpoint_queue)
        dispatcher = Path(tmp)/"public_dispatcher.rs"
        shutil.copyfile(HERE/dispatcher.name,dispatcher)
        window = Path(tmp) / "delivery_window.rs"
        shutil.copyfile(HERE / window.name, window)
        adaptive = Path(tmp) / "adaptive_delivery.rs"
        shutil.copyfile(HERE / adaptive.name, adaptive)
        eof = Path(tmp) / "eof_delivery.rs"
        shutil.copyfile(HERE / eof.name, eof)
        pipe = Path(tmp) / "retained_pipe.rs"
        shutil.copyfile(HERE / pipe.name, pipe)
        pages = Path(tmp) / "pipe_pages.rs"
        shutil.copyfile(HERE / pages.name, pages)
        skew = Path(tmp) / "write_skew.rs"
        shutil.copyfile(HERE / skew.name, skew)
        jitter = Path(tmp) / "release_jitter.rs"
        shutil.copyfile(HERE / jitter.name, jitter)
        padding = Path(tmp) / "checkpoint_padding.rs"
        shutil.copyfile(HERE / padding.name, padding)
        prefix = Path(tmp) / "prefix_distance.rs"
        shutil.copyfile(HERE / prefix.name, prefix)
        forwarding = Path(tmp) / "forward_clock.rs"
        shutil.copyfile(HERE / forwarding.name, forwarding)
        timing = Path(tmp) / "public_timing.rs"
        shutil.copyfile(HERE / timing.name, timing)
        distance = Path(tmp) / "history_distance.rs"
        shutil.copyfile(HERE / distance.name, distance)
        probability = Path(tmp) / "release_probability.rs"
        shutil.copyfile(HERE / probability.name, probability)
        continuation = Path(tmp) / "write_continuation.rs"
        shutil.copyfile(HERE / continuation.name, continuation)
        terminal = Path(tmp) / "terminal_output.rs"
        shutil.copyfile(HERE / terminal.name, terminal)
        staged = Path(tmp) / "staged_output.rs"
        shutil.copyfile(HERE / staged.name, staged)
        held = Path(tmp) / "held_writer.rs"
        shutil.copyfile(HERE / held.name, held)
        slots = Path(tmp) / "release_slots.rs"
        shutil.copyfile(HERE / slots.name, slots)
        checkpoint_time = Path(tmp) / "checkpoint_timing.rs"
        shutil.copyfile(HERE / checkpoint_time.name, checkpoint_time)
        clock_sim = Path(tmp) / "clock_simulator.rs"
        shutil.copyfile(HERE / clock_sim.name, clock_sim)
        wake_sim = Path(tmp) / "wake_simulator.rs"
        shutil.copyfile(HERE / wake_sim.name, wake_sim)
        order = Path(tmp) / "wake_order.rs"
        shutil.copyfile(HERE / order.name, order)
        wakes = Path(tmp) / "wake_schedule.rs"
        shutil.copyfile(HERE / wakes.name, wakes)
        dispatch = Path(tmp) / "adaptive_dispatch.rs"
        shutil.copyfile(HERE / dispatch.name, dispatch)
        schedule = Path(tmp) / "recipient_schedule.rs"
        shutil.copyfile(HERE / schedule.name, schedule)
        return_brackets = Path(tmp) / "recipient_return_brackets.rs"
        shutil.copyfile(HERE / return_brackets.name, return_brackets)
        reader = Path(tmp) / "reader_tail.rs"
        shutil.copyfile(HERE / reader.name, reader)
        bounded_menu = Path(tmp)/"bounded_pipe_menu.rs"
        shutil.copyfile(HERE / bounded_menu.name, bounded_menu)
        mailbox_laws = Path(tmp) / "mailbox_laws.rs"
        shutil.copyfile(HERE / mailbox_laws.name, mailbox_laws)
        placement = Path(tmp) / "mailbox_placement.rs"
        shutil.copyfile(HERE / placement.name, placement)
        stopped_game = Path(tmp) / "record_stopped_game.rs"
        shutil.copyfile(HERE / stopped_game.name, stopped_game)
        forecast = Path(tmp) / "progress_forecast.rs"
        shutil.copyfile(HERE / forecast.name, forecast)
        with lib.open("a") as output:
            output.write(f'#[path="{HERE.parent}/response-token-budget/adaptive_law.rs"] mod adaptive_law;\n')
            output.write(f'#[path="{HERE.parent}/padded-v2-terminal-view-distance/distance.rs"] mod distance;\n')
            output.write(f'#[path="{HERE.parent}/padded-v2-calibrated-mixture/calibration.rs"] mod calibration;\n')
            output.write("mod release_probability;\n")
            output.write("mod public_dispatcher;\n")
            output.write("mod checkpoint_queue;\n")
            output.write("mod release_slots;\n")
            output.write("mod checkpoint_padding;\n")
            output.write("mod checkpoint_timing;\n")
            output.write("mod clock_simulator;\n")
            output.write("mod wake_simulator;\n")
            output.write("mod wake_order;\n")
            output.write("mod wake_schedule;\n")
            output.write("mod release_jitter;\n")
            output.write("mod prefix_distance;\n")
            output.write("mod forward_clock;\n")
            output.write("mod public_timing;\n")
            output.write("mod history_distance;\n")
            output.write(f'#[path="{HERE}/record_stopped_view.rs"] mod record_stopped_view;\n')
            output.write("mod record_stopped_game;\n")
            output.write(f'#[path="{HERE}/prompt_ticket.rs"] mod prompt_ticket;\n')
            output.write(f'#[path="{HERE}/canonical_ticket.rs"] mod canonical_ticket;\n')
            output.write("mod progress_forecast;\n")
            output.write(f'#[path="{HERE}/progress_forecast_game.rs"] mod progress_forecast_game;\n')
            output.write(f'#[path="{HERE}/record_stopped_distance.rs"] mod record_stopped_distance;\n')
            output.write(f'#[path="{HERE}/mailbox_pipe.rs"] mod mailbox_pipe;\n')
            output.write("mod bounded_pipe_menu;\n")
            output.write("mod mailbox_laws;\n")
            output.write(f'#[path="{HERE}/mailbox_retirement.rs"] mod mailbox_retirement;\n')
            output.write(f'#[path="{HERE}/embedding_division.rs"] mod embedding_division;\n')
            output.write("mod mailbox_placement;\n")
            output.write(f'#[path="{HERE}/mailbox_policy.rs"] mod mailbox_policy;\n')
            output.write(f'#[path="{HERE}/mailbox_policy_law.rs"] mod mailbox_policy_law;\n')
            output.write("mod delivery_window;\n")
            output.write("mod adaptive_delivery;\n")
            output.write("mod eof_delivery;\n")
            output.write("mod retained_pipe;\n")
            output.write("mod write_skew;\n")
            output.write("mod write_continuation;\n")
            output.write("mod pipe_pages;\n")
            output.write("mod terminal_output;\n")
            output.write("mod staged_output;\n")
            output.write("mod held_writer;\n")
            output.write("mod reader_tail;\nmod recipient_schedule;\nmod adaptive_dispatch;\n")
            output.write("mod recipient_return_brackets;\n")
            output.write(f'#[path="{HERE}/recipient_probes.rs"] mod recipient_probes;\n')
            output.write(f'#[path="{HERE}/receipt_delivery.rs"] mod receipt_delivery;\n')
            output.write('mod addressed_delivery;\n')
        flags = [os.environ["ZDR_VERUS"], "--edition=2021", "--crate-type", "lib",
                 "--triggers-mode", "silent"]
        if exports is not None:
            exports = exports.resolve(strict=True)
            checkpoint = Path(tmp) / "readiness_checkpoint.rs"
            shutil.copyfile(HERE / checkpoint.name, checkpoint)
            recipient = Path(tmp) / "recipient_simulator.rs"
            shutil.copyfile(HERE / recipient.name, recipient)
            simulator = Path(tmp) / "failure_simulator.rs"
            shutil.copyfile(HERE / simulator.name, simulator)
            paired = Path(tmp) / "paired_failure.rs"
            shutil.copyfile(HERE / paired.name, paired)
            failure = Path(tmp) / "pre_eof_failure.rs"
            shutil.copyfile(HERE / failure.name, failure)
            deadlines = Path(tmp) / "public_deadlines.rs"
            shutil.copyfile(HERE / deadlines.name, deadlines)
            jittered = Path(tmp) / "jittered_recipient.rs"
            shutil.copyfile(HERE / jittered.name, jittered)
            deferred = Path(tmp) / "deferred_publication.rs"
            shutil.copyfile(HERE / deferred.name, deferred)
            publication = Path(tmp) / "queue_publication.rs"
            shutil.copyfile(HERE / publication.name, publication)
            with lib.open("a") as output:
                output.write("mod readiness_checkpoint;\n")
                output.write("mod recipient_simulator;\n")
                output.write("mod failure_simulator;\n")
                output.write("mod paired_failure;\n")
                output.write("mod pre_eof_failure;\n")
                output.write("mod public_deadlines;\n")
                output.write("mod jittered_recipient;\n")
                output.write("mod deferred_publication;\n")
                output.write(f'#[path="{HERE}/prompt_admission.rs"] mod prompt_admission;\n')
                output.write("mod sealed_reader;\nmod queue_publication;\n")
                output.write(f'#[path="{HERE}/answer_length.rs"] mod answer_length;\n')
            flags += ["-L", f"dependency={exports}"]
            for name, stem in (("tokenizer_std_specs","std"), ("confined_inference","inference")):
                flags += ["--import", f"{name}={exports}/{stem}.vir",
                          "--extern", f"{name}={exports}/lib{name}.rlib"]
            # Run the verified table predicate over the compiled inference export.
            table_main = Path(tmp) / "table_main.rs"
            sealed_reader = Path(tmp)/"sealed_reader.rs"
            shutil.copyfile(HERE/sealed_reader.name,sealed_reader)
            table_main.write_text('mod sealed_reader;\n'
                                  f'#[path="{HERE}/prompt_admission.rs"] mod prompt_admission;\n'
                                  f'#[path="{HERE}/answer_length.rs"] mod answer_length;\n'
                                  'fn main() {\n'
                                  '    assert!(answer_length::check_table());\n'
                                  '    let record = *b"V3A1\\x00\\x00\\x00\\x02\\x00\\x00\\xde\\x6c\\x00\\x00\\xde\\x6c";\n'
                                  '    let mut bytes = [0xffu8;1024];\n'
                                  '    assert!(sealed_reader::open_record(&record[..15],&mut bytes).is_none());\n'
                                  '    assert!(sealed_reader::open_record(&[0;16],&mut bytes).is_none());\n'
                                  '    let mut eos = record;\n'
                                  '    eos[4..8].copy_from_slice(&1u32.to_be_bytes());\n'
                                  '    eos[8..12].copy_from_slice(&151643u32.to_be_bytes());\n'
                                  '    eos[12..].fill(0);\n'
                                  '    assert_eq!(sealed_reader::open_record(&eos,&mut bytes),Some(&[][..]));\n'
                                  '    let mut invalid_id = record;\n'
                                  '    invalid_id[8..12].copy_from_slice(&151669u32.to_be_bytes());\n'
                                  '    assert!(confined_inference::v3_wire::decode_reply(&invalid_id).is_some());\n'
                                  '    assert!(sealed_reader::open_record(&invalid_id,&mut bytes).is_none());\n'
                                  '    let mut suffix = sealed_reader::open_record(&record,&mut bytes).unwrap();\n'
                                  '    let expected = [32u8;256];\n'
                                  '    assert_eq!(suffix, &expected[..]);\n'
                                  '    let mut enrolled = [0xa5;confined_inference::v3_wire::DELIVERY_CAPACITY];\n'
                                  '    assert_eq!(sealed_reader::open_record(&record,&mut enrolled),Some(&expected[..]));\n'
                                  '    let size = expected.len();\n'
                                  '    for n in [0, 1, 3, 1024] {\n'
                                  '        let offset = size - suffix.len();\n'
                                  '        let count = n.min(suffix.len());\n'
                                  '        assert_eq!(sealed_reader::read_sealed(&mut suffix,n).unwrap(), &expected[offset..offset+count]);\n'
                                  '    }\n'
                                  '    assert_eq!(sealed_reader::read_sealed(&mut suffix,0),Some(&[][..]));\n'
                                  '    assert!(sealed_reader::read_sealed(&mut suffix,1).is_none());\n'
                                  '    assert!(sealed_reader::read_sealed(&mut suffix,usize::MAX).is_none());\n'
                                  '    assert!(prompt_admission::check_tables());\n'
                                  '    assert!(prompt_admission::check_compositions());\n'
                                  '    assert!(prompt_admission::check_decompositions());\n'
                                  '    assert!(prompt_admission::check_ascii_template());\n'
                                  '}\n')
            executable = Path(tmp) / "check_tables"
            table_flags = flags.copy()
            table_flags[table_flags.index("--crate-type") + 1] = "bin"
            subprocess.run([*table_flags, "--no-cheating", "--compile", table_main, "-o", executable],
                           cwd=tmp, check=True)
            subprocess.run([executable], cwd=tmp, check=True)
        if transport_boundary:
            approval_cut = runpy.run_path(str(HERE / "check_approval_cut.py"))
            if uniform_source is None:
                approval_cut["check"](Path(tmp) / "approval-boundary")
            else:
                deps = runpy.run_path(str(HERE / "check_uniform_unpack_source.py"))["inference_dependencies"]
                approval_cut["check"](Path(tmp) / "approval-boundary", uniform_source / "tee/boundary", deps(exports))
            stream = Path(tmp)/"dispatcher_stream.rs"
            shutil.copyfile(HERE/stream.name,stream)
            bridge = Path(tmp)/"receipt_transport_cut.rs"
            shutil.copyfile(HERE/bridge.name,bridge)
            peer_cut = Path(tmp)/"receipt_peer_cut.rs"
            shutil.copyfile(HERE/peer_cut.name,peer_cut)
            atomic_slot = Path(tmp)/"atomic_publication.rs"
            shutil.copyfile(HERE/atomic_slot.name,atomic_slot)
            probe_game = Path(tmp)/"atomic_probe_game.rs"
            shutil.copyfile(HERE/probe_game.name,probe_game)
            stack_view = Path(tmp)/"stack_latch_view.rs"
            shutil.copyfile(HERE/stack_view.name,stack_view)
            placed_path = Path(tmp)/"notification_placement.rs"
            shutil.copyfile(HERE/placed_path.name,placed_path)
            public_path = Path(tmp)/"public_notification_path.rs"
            shutil.copyfile(HERE/public_path.name,public_path)
            erasure = runpy.run_path(str(HERE.parent / "offer-verifier-queries/erasure.py"))
            adapter = (HERE.parents[1] / "tee/boundary/src/nitro_client.rs").read_text()
            original = erasure["body"](adapter, "verify_claims")
            observed = erasure["body"](public_path.read_text(), "verify_claims_observed")
            if erasure["erase"](original) != erasure["erase"](observed):
                raise ValueError("clock observation changed executable claims verification")
            isolated = Path(tmp)/"isolated_application.rs"
            shutil.copyfile(HERE/isolated.name,isolated)
            stream_article = Path(tmp)/"isolated_stream.rs"
            shutil.copyfile(HERE/stream_article.name,stream_article)
            counts = Path(tmp)/"isolated_counts.rs"
            shutil.copyfile(HERE/counts.name,counts)
            qwen = Path(tmp)/"isolated_qwen.rs"
            shutil.copyfile(HERE/qwen.name,qwen)
            risk = Path(tmp)/"read_risk.rs"
            shutil.copyfile(HERE/risk.name,risk)
            receiver_game = Path(tmp)/"atomic_receiver_game.rs"
            shutil.copyfile(HERE/receiver_game.name,receiver_game)
            lengths = Path(tmp)/"read_length_forecast.rs"
            shutil.copyfile(HERE/lengths.name,lengths)
            progress = Path(tmp)/"read_progress_forecast.rs"
            shutil.copyfile(HERE/progress.name,progress)
            slack = Path(tmp)/"read_slack_forecast.rs"
            shutil.copyfile(HERE/slack.name,slack)
            ticket_mass = Path(tmp)/"read_ticket_mass.rs"
            shutil.copyfile(HERE/ticket_mass.name,ticket_mass)
            history_law = Path(tmp)/"read_history_law.rs"
            shutil.copyfile(HERE/history_law.name,history_law)
            strategy_law = Path(tmp)/"read_strategy_law.rs"
            shutil.copyfile(HERE/strategy_law.name,strategy_law)
            tape_law = Path(tmp)/"read_tape_law.rs"
            shutil.copyfile(HERE/tape_law.name,tape_law)
            horizon = Path(tmp)/"read_horizon.rs"
            shutil.copyfile(HERE/horizon.name,horizon)
            private_prefix = Path(tmp)/"read_private_prefix.rs"
            shutil.copyfile(HERE/private_prefix.name,private_prefix)
            buffered = Path(tmp)/"buffered_publication.rs"
            shutil.copyfile(HERE/buffered.name,buffered)
            poll_budget=Path(tmp)/"adaptive_poll_budget.rs"
            shutil.copyfile(HERE/poll_budget.name,poll_budget)
            shutil.copyfile(HERE/"receipt_wire_bounds.rs",Path(tmp)/"receipt_wire_bounds.rs")
            for name in ("joined_physical_receipt.rs","joined_generation_credit.rs","joined_service_cut.rs","joined_stopped_retirement.rs","joined_wire_stops.rs","joined_unsigned_credit.rs"):
                shutil.copyfile(HERE/name,Path(tmp)/name)
            shutil.copyfile(HERE/"signed_receipt_order.rs",Path(tmp)/"signed_receipt_order.rs")
            receipt_time=Path(tmp)/"receipt_time_profile.rs"
            shutil.copyfile(HERE/receipt_time.name,receipt_time)
            after_cut = Path(tmp)/"read_after_cut.rs"
            shutil.copyfile(HERE/after_cut.name,after_cut)
            authenticated = Path(tmp)/"read_authenticated_body.rs"
            shutil.copyfile(HERE/authenticated.name,authenticated)
            capacity = Path(tmp)/"read_public_capacity.rs"
            shutil.copyfile(HERE/capacity.name,capacity)
            trace_overlap = Path(tmp)/"read_trace_overlap.rs"
            shutil.copyfile(HERE/trace_overlap.name,trace_overlap)
            with lib.open("a") as output:
                # The direct slot imports its supervisor and admission proofs as submodules.
                for dependency in ("mailbox_owner.rs", "mailbox_admission.rs"):
                    shutil.copyfile(HERE / dependency, Path(tmp) / dependency)
                for name in ("immutable_checkpoint_handoff", "checked_receipt_epoch",
                             "joined_slot_handoff", "checked_slot_decoder", "checked_slot_reads",
                             "checked_slot_reconstruction", "checked_slot_coupling", "direct_preparation", "staged_receipt_gate", "staged_source",
                             "staged_joint_view", "staged_joint_kernel", "withheld_guard_law", "withheld_guard_joint", "response_preparation", "response_exchange",
                             "causal_host_test", "peer_response_keys", "response_slot_handoff",
                             "response_transport_prefix", "service_supervisor", "public_retirement"):
                    shutil.copyfile(HERE / f"{name}.rs", Path(tmp) / f"{name}.rs")
                    output.write(f"mod {name};\n")
                output.write("mod receipt_time_profile;\nmod adaptive_poll_budget;\nmod buffered_publication;\nmod read_private_prefix;\nmod read_after_cut;\nmod read_authenticated_body;\nmod read_public_capacity;\nmod read_trace_overlap;\nmod read_horizon;\nmod read_tape_law;\nmod read_strategy_law;\nmod read_history_law;\nmod read_ticket_mass;\nmod read_slack_forecast;\nmod read_progress_forecast;\nmod read_length_forecast;\nmod isolated_qwen;\nmod read_risk;\nmod isolated_counts;\nmod isolated_stream;\nmod isolated_application;\nmod stack_latch_view;\nmod notification_placement;\nmod public_notification_path;\nmod atomic_receiver_game;\nmod atomic_probe_game;\nmod atomic_publication;\nmod receipt_peer_cut;\nmod receipt_transport_cut;\nmod dispatcher_stream;\n")
            strict_boundary = Path(tmp) / "approval-boundary"
            flags += ["--import", f"date_boundary={strict_boundary}/dates.vir",
                      "--extern", f"date_boundary={strict_boundary}/libdate_boundary.rlib"]
            flags += ["--import",f"confined_boundary={exports}/boundary.vir",
                      "--extern",f"confined_boundary={exports}/libconfined_boundary.rlib"]
        if canonical_client:
            for name in ("fixed_utf8.rs", "rejection_padding.rs", "canonical_input.rs"):
                shutil.copyfile(HERE / name, Path(tmp) / name)
            with lib.open("a") as output:
                for module in ("canonical_client_send", "canonical_slot_exchange", "canonical_request_fifo",
                               "canonical_exchange_routes", "canonical_route_sample", "preloaded_request_proof", "preloaded_candidate"):
                    shutil.copyfile(HERE / f"{module}.rs", Path(tmp) / f"{module}.rs")
                    output.write(f"mod {module};\n")
        if uniform_exchange:
            runpy.run_path(str(HERE / "check_refused_exchange_source.py"))["check"](uniform_source, uniform_decode, allocation_free_withheld, common_refusal)
            shutil.copyfile(HERE / "refused_exchange.rs", Path(tmp) / "refused_exchange.rs")
            shutil.copyfile(HERE / "owner_admission.rs", Path(tmp) / "owner_admission.rs")
            with lib.open("a") as output:
                output.write("mod owner_admission;\nmod refused_exchange;\n")
        if uniform_decode:
            shutil.copyfile(HERE / "postcut_decode.rs", Path(tmp) / "postcut_decode.rs")
            shutil.copyfile(HERE / "closed_publication_joint.rs", Path(tmp) / "closed_publication_joint.rs")
            runpy.run_path(str(HERE / "check_aead_game_costs.py"))["check"]()
            for name in ("retirement_budget.rs", "isa_quota_cut.rs", "isa_quota_cursor.rs", "isa_quota_stages.rs"):
                shutil.copyfile(HERE / name, Path(tmp) / name)
            for nested in ("tokenizer_dispatch_prefix.rs", "prepare_avx2_pcs.rs", "deployed_tokenizer_prefix.rs", "tokenizer_grant_coupling.rs", "tokenizer_grant_pcs.rs", "tokenizer_public_loader.rs", "tokenizer_public_libc_table.rs"):
                shutil.copyfile(HERE / nested, Path(tmp) / nested)
            shutil.copyfile(HERE / "prepare_avx2_cost.rs", Path(tmp) / "prepare_avx2_cost.rs")
            shutil.copyfile(HERE / "prepare_scalar_cost.rs", Path(tmp) / "prepare_scalar_cost.rs")
            runpy.run_path(str(HERE / "stage_worker_open.py"))["stage"](Path(tmp))
            for transport in ("worker_transport_window.rs", "worker_transport_table.rs"):
                shutil.copyfile(HERE / transport, Path(tmp) / transport)
            shutil.copyfile(HERE / "physical_stop_stream.rs", Path(tmp) / "physical_stop_stream.rs")
            shutil.copyfile(HERE / "retirement_calendar.rs", Path(tmp) / "retirement_calendar.rs")
            shutil.copyfile(HERE / "guest_vdso_count.rs", Path(tmp) / "guest_vdso_count.rs")
            for name in ("private_origin_floor.rs","private_origin_pcs.rs","private_notice_window.rs","private_notice_pcs.rs"):
                shutil.copyfile(HERE / name, Path(tmp) / name)
            shutil.copyfile(HERE / "guest_exchange_floor.rs", Path(tmp) / "guest_exchange_floor.rs")
            shutil.copyfile(HERE / "client_receipt_floor.rs", Path(tmp) / "client_receipt_floor.rs")
            shutil.copyfile(HERE / "client_service_floor.rs", Path(tmp) / "client_service_floor.rs")
            shutil.copyfile(HERE / "service_generation_grants.rs", Path(tmp) / "service_generation_grants.rs")
            shutil.copyfile(HERE / "generation_residual.rs", Path(tmp) / "generation_residual.rs")
            shutil.copyfile(HERE / "service_model_floor.rs", Path(tmp) / "service_model_floor.rs")
            shutil.copyfile(HERE / "service_exchange_floor.rs", Path(tmp) / "service_exchange_floor.rs")
            shutil.copyfile(HERE / "relay_wire_release.rs", Path(tmp) / "relay_wire_release.rs")
            for name in ("wire_cleanup.rs","wire_cleanup_pmu.rs"):
                shutil.copyfile(HERE / name, Path(tmp) / name)
            shutil.copyfile(HERE / "seeded_wire_count.rs", Path(tmp) / "seeded_wire_count.rs")
            shutil.copyfile(HERE / "wire_count_reconstruction.rs", Path(tmp) / "wire_count_reconstruction.rs")
            for name in ("joined_count_reconstruction.rs","joined_residual_budget.rs"):
                shutil.copyfile(HERE / name, Path(tmp) / name)
            shutil.copyfile(HERE / "joint_isa_grants.rs", Path(tmp) / "joint_isa_grants.rs")
            shutil.copyfile(HERE / "wire_host_retirement.rs", Path(tmp) / "wire_host_retirement.rs")
            shutil.copyfile(HERE / "public_bootstrap.rs", Path(tmp) / "public_bootstrap.rs")
            shutil.copyfile(HERE / "stopped_host_work.rs", Path(tmp) / "stopped_host_work.rs")
            shutil.copyfile(HERE / "public_host_retirement.rs", Path(tmp) / "public_host_retirement.rs")
            shutil.copyfile(HERE / "serial_service_proxy.rs", Path(tmp) / "serial_service_proxy.rs")
            shutil.copyfile(HERE / "private_fixed_relay.rs", Path(tmp) / "private_fixed_relay.rs")
            shutil.copyfile(HERE / "host_sweep_history.rs", Path(tmp) / "host_sweep_history.rs")
            shutil.copyfile(HERE / "host_sweep_bounds.rs", Path(tmp) / "host_sweep_bounds.rs")
            shutil.copyfile(HERE / "host_exchange_window.rs", Path(tmp) / "host_exchange_window.rs")
            for nested in ("stack_send_window.rs", "stack_send_table.rs", "stack_response_window.rs", "stack_response_table.rs", "worker_response_window.rs", "worker_response_table.rs", "worker_publication_window.rs", "worker_publication_table.rs", "worker_altstack_window.rs", "worker_altstack_table.rs", "notification_receipt.rs", "notification_receipt_table.rs", "notification_release.rs", "notification_release_table.rs", "notification_wait.rs", "notification_start_table.rs", "notification_birth.rs", "dispatcher_birth_table.rs", "sibling_quantum.rs", "startup_memory.rs", "startup_write_table.rs", "sibling_window.rs", "dispatcher_parent_table.rs", "child_start_window.rs", "child_start_table.rs", "clone_interleaving.rs", "clone_pc_table.rs", "raw_retirement.rs", "checkpoint_window.rs", "checkpoint_pc_table.rs", "checkpoint_fresh.rs", "checkpoint_fresh_table.rs", "cleanup_grants.rs", "cleanup_cursor.rs", "prepare_release_cut.rs", "prepare_join.rs", "prepare_scalar_pcs.rs", "auth_record_table.rs", "auth_first_read_interval.rs", "auth_first_read_table.rs", "auth_interval.rs", "auth_interval_table.rs", "entry_copy_window.rs", "entry_copy_table.rs", "startup_descriptor_table.rs", "preloaded_read_count.rs", "recipient_callback_count.rs", "genuine_window.rs", "genuine_pc_table.rs", "genuine_eof_table.rs", "authenticated_entry.rs", "authenticated_entry_table.rs"):
                shutil.copyfile(HERE / nested, Path(tmp) / nested)
            with lib.open("a") as output:
                output.write("mod retirement_budget;\nmod retirement_calendar;\nmod prepare_scalar_cost;\nmod prepare_avx2_cost;\n")
            for module in ("startup_descriptor", "host_counter_prefix", "host_counter_partition", "two_guest_retirement", "fixed_read_count", "aead_instruction_count", "retired_epoch", "worker_instruction_count", "generate_instruction_count", "sidecar_instruction_count", "native_stage_count", "instruction_count_game"):
                shutil.copyfile(HERE / f"{module}.rs", Path(tmp) / f"{module}.rs")
            with lib.open("a") as output:
                output.write("mod startup_descriptor;\nmod host_counter_prefix;\nmod host_counter_partition;\nmod two_guest_retirement;\nmod postcut_decode;\nmod closed_publication_joint;\nmod fixed_read_count;\nmod aead_instruction_count;\nmod retired_epoch;\nmod worker_instruction_count;\nmod generate_instruction_count;\nmod sidecar_instruction_count;\nmod native_stage_count;\nmod instruction_count_game;\n")
        if shared_record:
            flags += ["--cfg", "shared_record"]
        if relay_packet:
            runpy.run_path(str(HERE.parent / "v3-relay-packet-privacy/joint_check.py"))["check"](lib, flags, exports)
        else:
            subprocess.run([*flags, "--no-cheating", lib], cwd=tmp, check=True)
        if uniform_exchange:
            refused = Path(tmp) / "refused_exchange.rs"
            reject_mutations(lib, flags, refused, "prepare",
                             (("Role::Cover(byte) => *byte == 1", "Role::Cover(_) => true"),))
            reject_mutations(lib, flags, refused, "genuine_read_exchange",
                             (("Progress::Done if !complete=>Progress::Failed", "Progress::Done if !complete=>Progress::Done"),))
            reject_mutations(lib, flags, refused, "genuine_prompt_payload",
                             (("admitted==(prompt.len()<=64 && vstd::utf8::valid_utf8(prompt))",
                               "admitted==(prompt.len()<=64)"),))
            reject_mutations(lib, flags, refused, "cover_input", (
                ("let admitted=encoded & (decision[0]==1);","let admitted=encoded;"),
                ("if !full {return None;}","if !full {return Some(false);}"),
            ))
            reject_mutations(lib, flags, refused, "encoder_reply_prefix",
                             (("used!=wire::REQUEST_BYTES || !eof || !success",
                               "used!=wire::REQUEST_BYTES || !success"),))
            reject_mutations(lib, flags, refused, "owner_admission_bit",
                             (("    admitted as u8\n}", "    (!admitted) as u8\n}"),))
            reject_mutations(lib, flags, refused, "encoded_owner_decision",
                             (("body[i]==0u8 { Some(0) }", "body[i]==0u8 { Some(1) }"),))
            reject_mutations(lib, flags, refused, "cover_owner_send",
                             (("input.is_prefix_of(transcript) && (hello_record(preload)",
                               "(hello_record(preload)"),))
            reject_mutations(lib, flags, refused, "cover_owner_exchange", (
                ("Some(bit)=>preload.push(bit)+later,None=>preload",
                 "Some(bit)=>preload.push(bit)+later,None=>preload.push(1u8)"),
                ("qwen::evaluator(weights)(pre::user(private),cancelled)",
                 "qwen::evaluator(weights)(pre::user(preload),cancelled)"),
                ("next,io,admitted,inbound,opening,dest","next,io,true,inbound,opening,dest"),
                ("_=>Path::OwnerNotice(cue_descriptor),",
                 "_=>Path::Read(receive::<P,I,D>(next,io,admitted,inbound,opening,dest)),"),
            ))
            reject_mutations(lib, flags, refused, "cover_input_send",
                             (("(Some(admitted),Progress::Done)=(admission,release)",
                               "(Some(admitted),_)=(admission,release)"),))
            reject_mutations(lib, flags, refused, "receive",
                             (("if valid & admitted {", "if valid {"),))
            reject_mutations(lib, flags, refused, "stopped",
                             (("published.unwrap()<deadline", "published.unwrap()<=deadline"),))
        if uniform_decode:
            reject_mutations(lib, flags, Path(tmp) / "staged_source.rs", "closed_source_reads",
                             (("let accept=part.len()<=1024 && probe==Some(fifo::Reply::Eof);",
                               "let accept=part.len()<=1024;"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_source.rs", "closed_publication", (
                ("input.is_some() && (b.len()==0 || w.stage.receipt.unwrap().1)", "input.is_some()"),
                ("let bytes=if allowed {b.take(k as int)}", "let bytes=if allowed {b}"),
                ("if r is Pending {wrote}", "if r is Pending {w}"),
                ("if r is Pending {wrote}", "if false {wrote}"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "sampled_receipt_gate",
                             (("visible && c.target<=checked && checked<limit", "visible && c.target<=checked && checked<=limit"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_reads.rs", "sidecar_prefix",
                             (("sidecar_cursor(s,f).sent+n==body(f).len()", "sidecar_cursor(s,f).sent+n<=body(f).len()"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_reads.rs", "sidecar_observed_step",
                             (("SidecarEvent::Copy(n)=>Op::Publish(n)", "SidecarEvent::Copy(n)=>Op::Other"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_source.rs", "closed_sidecar_source",
                             (("let width=reads::sidecar_cursor(s,f).sent+s.copied;\n        let bytes=closed_input",
                               "let width=reads::sidecar_cursor(s,f).sent;\n        let bytes=closed_input"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_source.rs", "timed_closed_publication", (
                ("timer.receipt.unwrap().0+c.delay<=checked", "at<deadline && timer.receipt.unwrap().0+c.delay<=checked"),
                ("input.is_some() && (s.published==0 || timer.receipt.unwrap().1)", "input.is_some()"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "closed_publication_joint.rs", "published_probe", (
                ("&&& d.state.stage.closed==!(r is Pending)", "&&& d.state.stage.closed"),
                ("&& w.stage.receipt.unwrap().1 {k} else {0nat}", "&& w.stage.receipt.unwrap().1 && !(r is Pending) {k} else {0nat}"),
                ("fifo::Probe::Count=>n==m", "fifo::Probe::Count=>true"),
                ("(n>0)==(m>0) && same_closed", "(n>0)==(m>0)"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "closed_publication_joint.rs", "queued_cursor",
                             (("let advanced=cursor+fifo::consumed(reply);", "let advanced=cursor;"),))
            reject_mutations(lib, flags, Path(tmp) / "closed_publication_joint.rs", "framed_publication", (
                ("w.emitted+frame.subrange(pos,pos+inflight)", "w.emitted"),
                ("p.1.stage.closed==!(s.outcome is Pending)", "p.1.stage.closed"),
                ("p.0.len()==s.accepted", "p.0.len()==answer.len()"),
            ))
            reject_callback_mutations(lib, flags)
            reject_genuine_mutations(lib, flags)
            reject_descriptor_mutations(lib, flags)
            reject_copy_retirement_mutations(lib, flags)
            reject_mutations(lib, flags, Path(tmp) / "auth_first_read_interval.rs", "record_stop",
                             (("record::positions(pc).contains(n-length(c))",
                               "record::positions(pc).contains(n-length(c)+1)"),),
                             module="retired_epoch::first_read")
            reject_mutations(lib, flags, Path(tmp) / "auth_first_read_interval.rs", "stopped",
                             (("if c.warm_statx && n>=2877 {1int} else {0int}",
                               "0int"),),
                             module="retired_epoch::first_read")
            checkpoint = Path(tmp) / "checkpoint_window.rs"
            reject_mutations(lib, flags, checkpoint, "visit_ledger",
                             (("visit_rank(f,r)==visit_rank(f,r.drop_last())+1", "visit_rank(f,r)>visit_rank(f,r.drop_last())"),),
                             module="retired_epoch::checkpoint")
            reject_mutations(lib, flags, checkpoint, "repeated",
                             (("let n=visits(r,site);", "let n=1nat;"),),
                             module="retired_epoch::checkpoint")
            reject_mutations(lib, flags, Path(tmp) / "checkpoint_fresh.rs", "joined",
                             (("whole.runs==head.runs+suffix.runs", "whole.runs==head.runs"),),
                             module="retired_epoch::checkpoint::fresh")
            reject_mutations(lib, flags, Path(tmp) / "child_start_window.rs", "observed",
                             (("birth::selected(reg,post,birth.child)==birth::table::child()", "true"),),
                             module="retired_epoch::checkpoint::birth::startup")
            reject_mutations(lib, flags, Path(tmp) / "sibling_window.rs", "observed",
                             (("prefix(selected(reg,post,b.creator),table::parent()+dispatcher::pcs())", "true"),),
                             module="retired_epoch::checkpoint::birth::siblings")
            memory = Path(tmp) / "startup_memory.rs"
            reject_mutations(lib, flags, memory, "cell",
                             (("if owns(!child,a) {0}", "if !owns(child,a) {0}"),),
                             module="retired_epoch::checkpoint::birth::memory")
            reject_mutations(lib, flags, memory, "split",
                             (("Owner::Child=>c(a)", "Owner::Child=>p(a)"),),
                             expected="assertion failed", module="retired_epoch::checkpoint::birth::memory")
            reject_mutations(lib, flags, Path(tmp) / "sibling_quantum.rs", "compared",
                             (("a.registered==b.registered,", "true,"),),
                             expected="precondition not satisfied", module="retired_epoch::checkpoint::birth::quantum")
            reject_mutations(lib, flags, Path(tmp) / "notification_wait.rs", "observed",
                             (("selected(reg,post,second.child)==notification::child()", "true"),),
                             expected="assertion failed", module="retired_epoch::checkpoint::birth::notification::wait")
            release = Path(tmp) / "notification_release.rs"
            reject_mutations(lib, flags, release, "tail_amount",
                             (("&&& published && fee==113 ==> rows.last()==0xdb8e8c",
                               "&&& published && fee==113 ==> rows.last()==0xdb8e8c && k.send==Some(1)"),),
                             module="retired_epoch::checkpoint::birth::notification::wait::release")
            reject_mutations(lib, flags, release, "observed",
                             (("+super::length(r)+parent+d", "+super::length(r)+parent+d+1"),),
                             module="retired_epoch::checkpoint::birth::notification::wait::release")
            notify = Path(tmp) / "notification_birth.rs"
            reject_mutations(lib, flags, notify, "observed",
                             (("selected(reg,mid,first.creator)==second_create()", "true"),),
                             module="retired_epoch::checkpoint::birth::notification")
            reject_mutations(lib, flags, notify, "third",
                             (("row.task!=p && row.task!=c && row.task!=n", "row.task!=p && row.task!=c"),),
                             module="retired_epoch::checkpoint::birth::notification")
            birth = Path(tmp) / "clone_interleaving.rs"
            reject_mutations(lib, flags, birth, "fork_amount",
                             (("selected(reg,pre,c).len()==0", "true"),),
                             module="retired_epoch::checkpoint::birth")
            reject_mutations(lib, flags, birth, "independent",
                             (("mem:join(s.mem,v.1)", "mem:v.1"),),
                             expected="assertion failed", module="retired_epoch::checkpoint::birth")
            cleanup = Path(tmp) / "cleanup_cursor.rs"
            reject_mutations(lib, flags, cleanup, "transition",
                             (("Point::Ids(4,r+12)", "Point::Ids(4,r+4)"),),
                             module="retired_epoch::first_read::cleanup")
            reject_mutations(lib, flags, cleanup, "decoded",
                             (("if b>=5 {1int} else {0int})+b", "if b>=6 {1int} else {0int})+b"),),
                             module="retired_epoch::first_read::cleanup")
            grants = Path(tmp) / "cleanup_grants.rs"
            reject_mutations(lib, flags, grants, "refines",
                             (("n+other(h),public_pc(e)", "n+other(h)+1,public_pc(e)"),),
                             module="retired_epoch::prepare::grants")
            reject_mutations(lib, flags, grants, "adaptive",
                             (("&&& auth::outside(reg,c.capture.runs,t,None)==other(h)", "&&& true"),),
                             expected="assertion failed", module="retired_epoch::prepare::grants")
            reject_mutations(lib, flags, Path(tmp) / "tokenizer_dispatch_prefix.rs", "paired",
                             (("-77<=d<=14782", "-77<=d<=14781"),),
                             module="retired_epoch::prepare::dispatch")
            reject_mutations(lib, flags, Path(tmp) / "deployed_tokenizer_prefix.rs", "at_leaf",
                             (("pub const LEAF_SHIFT:u64=0x1000;", "pub const LEAF_SHIFT:u64=0x1010;"),),
                             module="retired_epoch::prepare::dispatch::deployed")
            reject_mutations(lib, flags, Path(tmp) / "tokenizer_grant_coupling.rs", "frontier",
                             (("funded(b,(native::length(v)-start) as nat,q)", "funded(b,(native::length(v)-start) as nat,q+1)"),),
                             expected="precondition not satisfied", module="retired_epoch::prepare::dispatch::deployed::grant")
            reject_mutations(lib, flags, Path(tmp) / "tokenizer_public_loader.rs", "lockstep",
                             (("y.pc==target(x.pc,p,l.repeat_iterations)", "true"),),
                             expected="precondition not satisfied", module="retired_epoch::prepare::dispatch::deployed::loader")
            join = Path(tmp) / "prepare_join.rs"
            reject_mutations(lib, flags, join, "accounted",
                             (("leaf::known(fee) && x.libc==leaf::pcs(fee)",
                               "leaf::known(fee)"),), module="retired_epoch::prepare")
            reject_mutations(lib, flags, join, "compose",
                             (("whole.runs==head.runs+body.runs", "whole.runs==head.runs"),),
                             module="retired_epoch::prepare")
            interval = Path(tmp) / "auth_interval.rs"
            reject_mutations(lib, flags, interval, "split",
                             (("if included(reg,x) && x.task==t {p+pcs.last()}",
                               "if included(reg,x) {p+pcs.last()}"),),
                             module="retired_epoch::authenticated")
            reject_mutations(lib, flags, interval, "unique",
                             (("n+if !key_match && n>table::INSERT_AFTER",
                               "n+1+if !key_match && n>table::INSERT_AFTER"),),
                             module="retired_epoch::authenticated")
            reject_eof_mutations(lib, flags)
            reject_wipe_mutations(lib, flags)
            reject_entry_mutations(lib, flags)
            reject_guest_scope_mutations(lib, flags)
            reject_counter_mutations(lib, flags)
            reject_mutations(lib, flags, Path(tmp) / "isa_quota_cut.rs", "observe",
                             (("instructions:x.instructions.subrange(a,b)",
                               "instructions:x.instructions.subrange(0,b-a)"),),
                             expected="assertion failed", module="retirement_budget::isa")
            reject_mutations(lib, flags, Path(tmp) / "isa_quota_cursor.rs", "locate",
                             (("return (i,q)", "return (i,0)"),),
                             module="retirement_budget::isa::cursor")
            raw = Path(tmp) / "raw_retirement.rs"
            reject_mutations(lib, flags, raw, "erasing_labels",
                             (("task:x.task,user_mode:x.user_mode,n:x.instructions",
                               "task:x.task,user_mode:false,n:x.instructions"),),
                             module="retirement_calendar::raw")
            reject_mutations(lib, flags, raw, "registration",
                             (("(r.tasks.len()-cap.len()) as nat,|_:int|0nat",
                               "(r.tasks.len()-cap.len()) as nat,|_:int|1nat"),),
                             module="retirement_calendar::raw")
            calendar = Path(tmp) / "retirement_calendar.rs"
            reject_mutations(lib, flags, calendar, "lower_forecast",
                             (("&&& b::available(p.releases)<=b::available(a.releases)", "&&& true"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, calendar, "authenticated_quota",
                             (("requires done+q<=epoch::authenticated::length(false),",
                               "requires done+q<=epoch::authenticated::length(false)+1,"),))
            reject_mutations(lib, flags, calendar, "conservation",
                             (("b::checked(reg,roster,ready,s.quantum,x.runs)",
                               "b::checked(reg,roster,ready,s.quantum+1,x.runs)"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, calendar, "reached",
                             (("&&& game::public_cost(z.profile,p)==f.0", "&&& true"),))
            reject_mutations(lib, flags, Path(tmp) / "fixed_read_count.rs", "same_work",
                             (("RETRY_POLL as nat*s.polls", "s.bytes+RETRY_POLL as nat*s.polls"),))
            reject_mutations(lib, flags, Path(tmp) / "aead_instruction_count.rs", "aligned_transport",
                             (("let payload_dest=((a%8+4)%8) as int", "let payload_dest=(a%8) as int"),))
            reject_mutations(lib, flags, Path(tmp) / "aead_instruction_count.rs", "service_request",
                             (("Route::Open(Open::AuthError)=>Some(Operation::Mismatch)",
                               "Route::Open(Open::AuthError)=>Some(Operation::Match)"),))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "tokenizer_ledger",
                             (("TOKENIZER_LIBC_CALLS:u64=800", "TOKENIZER_LIBC_CALLS:u64=799"),))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "same_writer_count",
                             (("c.other+worker::count(c.worker)+writer_count(bytes,c.window)",
                               "c.other+worker::count(c.worker)+writer_count(bytes,c.window)+if bytes[0]==0 {0nat} else {1nat}"),))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "round", (
                ("&&& worker::count(actual.charge.worker)==worker::count(planned.worker)", "&&& true"),
                ("&&& generate::steps(actual.charge.service,actual.charge.step)==generate::steps(planned.service,planned.step)", "&&& true"),
                ("&&& actual.charge.other==planned.other", "&&& true"),
                ("&&& public_writer(actual.charge.window)==public_writer(planned.window)", "&&& true"),
                ("&&& generate::count(actual.charge.service)==generate::count(planned.service)", "&&& true"),
                ("&&& gate_cost(z.profile,actual.charge.gate)==gate_cost(z.profile,planned.gate)", "&&& true"),
                ("Some((v,e.observation))", "Some((v,e.observation+1))"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "stopped",
                             (("&& reached(z,x.0,env,host,h.push(x.1),tape.skip(1))", ""),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "scheduled_cuts",
                             (("Native{frame:(z.census)(s,u,a,c,step).frame,charge:step}",
                               "(z.census)(s,u,a,c,step)"),))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "observed_count",
                             (("+generate::count(actual.service)+", "+"),))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "observed_count",
                             (("actual.other+worker::count(actual.worker)+", "actual.other+"),))
            reject_mutations(lib, flags, Path(tmp) / "retired_epoch.rs", "observed", (
                ("other:amount(reg,v.runs,Some(Component::Residual))","other:v.cut.other"),
                ("worker::count(c.worker)==amount(reg,r,Some(Component::Worker))","true"),
                ("gen::resets(c.service,c.step)==amount(reg,r,Some(Component::Reset))","true"),
                ("game::tokenizer_count(c.tokenizer)==amount(reg,r,Some(Component::Tokenizer))","true"),
                ("reads::cost(c.fixed_reads)==amount(reg,r,Some(Component::FixedReads))","true"),
                ("crypto::windows(crypto::Machine::Service,c.service_aead)==amount(reg,r,Some(Component::ServiceAead))","true"),
                ("crypto::windows(crypto::Machine::Client,c.client_aead)==amount(reg,r,Some(Component::ClientAead))","true"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "retired_epoch.rs", "physical_round",
                             (("amount(reg,v.runs,None)==game::public_cost(z.profile,p)", "true"),))
            reject_mutations(lib, flags, Path(tmp) / "worker_instruction_count.rs", "cached_response",
                             (("Cancellation::CachedBool=>15","Cancellation::CachedBool=>14"),
                              ("READY_ARRAY_RECEIVE:u64=156","READY_ARRAY_RECEIVE:u64=155"),))
            reject_mutations(lib, flags, Path(tmp) / "generate_instruction_count.rs", "inside_reset",
                             (("else if n==cut {inside}", "else if n==cut {0}"),))
            reject_mutations(lib, flags, Path(tmp) / "generate_instruction_count.rs", "inside_step",
                             (("if n==STEP_CALL {inside}", "if n<STEP_CALL {inside}"),))
            reject_mutations(lib, flags, Path(tmp) / "generate_instruction_count.rs", "boundaries",
                             (("Phase::Update=>back+BACK as nat", "Phase::Update=>0"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "generate_instruction_count.rs", "completed",
                             (("pub const COMPLETE:u64=1552495259;", "pub const COMPLETE:u64=1552495258;"),))
            reject_mutations(lib, flags, Path(tmp) / "generate_instruction_count.rs", "ledger",
                             (("progress(terminal(start,p))==progress(windows.last().begin)", "true"),))
            reject_mutations(lib, flags, Path(tmp) / "sidecar_instruction_count.rs", "refine_cost", (
                ("else if n==left {ReturnClass::Complete}", "else if n>0 && n==left {ReturnClass::Complete}"),
                ("ReturnClass::Interrupted=>7", "ReturnClass::Interrupted=>6"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "sidecar_instruction_count.rs", "completed",
                             (("19+23+46_107_066", "19+22+46_107_066"),))
            reject_mutations(lib, flags, Path(tmp) / "sidecar_instruction_count.rs", "refine_window",
                             (("w.replies).cost,w.begin,w.end)", "w.replies).cost,w.begin,w.end+1)"),))
            reject_mutations(lib, flags, Path(tmp) / "sidecar_instruction_count.rs", "balanced_plan_refines",
                             (("+balanced_delta(classes.last())", "+delta(classes.last())"),))
            reject_mutations(lib, flags, Path(tmp) / "sidecar_instruction_count.rs", "normalize_window",
                             (("Profile::Balanced=>slice(gate_decoder()+BALANCED_PREFIX as nat+balanced_loop",
                               "Profile::Balanced=>slice(gate_decoder()+13+balanced_loop"),))
            reject_mutations(lib, flags, Path(tmp) / "sidecar_instruction_count.rs", "terminal_windows",
                             (("let wb=Window{replies:seq![br],begin:lo,end:hi}",
                               "let wb=Window{replies:seq![br],begin:0,end:hi}"),))
            reject_mutations(lib, flags, Path(tmp) / "native_stage_count.rs", "marker_status",
                (("t.last()==Boundary::WriteStatus(0)", "t.last()==Boundary::WriteStatus(1)"),))
            reject_mutations(lib, flags, Path(tmp) / "native_stage_count.rs", "allowed_ffi", (
                ("Boundary::WriteArgs(h.output_fd,h.address))", "Boundary::WriteArgs(data,h.address))"),
                ("Boundary::GateArgs(h.address,receipt))", "Boundary::GateArgs(h.address,true))"),))
            reject_mutations(lib, flags, Path(tmp) / "native_stage_count.rs", "native_cut", (
                ("WRITE_TRAP as nat+RETRY as nat*k", "WRITE as nat+RETRY as nat*k"),
                ("if allowed && returned!= -4", "if receipt && allowed && returned!= -4"),))
            reject_mutations(lib, flags, Path(tmp) / "instruction_count_game.rs", "observed_count",
                             (("gate::raw_window(z.profile,actual.decoder_frame@,actual.decoder)",
                               "gate::raw_window(gate::Profile::Original,actual.decoder_frame@,actual.decoder)"),))
            postcut = Path(tmp) / "postcut_decode.rs"
            reject_mutations(lib, flags, postcut, "select_record",
                             (("record[i]=(byte & mask) | (fallback & !mask);", "record[i]=byte;"),),
                             "invariant not satisfied at end of loop body")
            reject_mutations(lib, flags, postcut, "finish",
                             (("let decision=if !ready {Decision::NoReady}", "let decision=if !ready {Decision::NoReply}"),))
            reject_mutations(lib, flags, postcut, "finish",
                             (("if release {Some(reply.len)}", "if release && reply.len!=0 {Some(reply.len)}"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, postcut, "native_release_condition",
                             (("(status | disposition)!=0", "(status & disposition)!=0"),))
            reject_mutations(lib, flags, postcut, "joined_output",
                             (("if !open_succeeds {return Output::OpenFailed;}", "if !open_succeeds {return Output::Withheld;}"),))
            reject_mutations(lib, flags, postcut, "writer_prefix_cost",
                             (("instructions:s.instructions+11,..s","instructions:s.instructions+12,..s"),))
            reject_mutations(lib, flags, postcut, "route_work_bounds",
                             (("WriteRoute::CancellationCheck=>93","WriteRoute::CancellationCheck=>94"),))
            reject_mutations(lib, flags, postcut, "cover_sidecar", (
                ("if closing || !forwarded {None}", "if closing {None}"),
                ("Some((_,true)) => taken", "Some((_,true)) => None"),
                ("if zero_gate==Some(stamp) => Some(sentinel())", "if zero_gate.is_some() => Some(sentinel())"),
                ("if zero_gate==Some(stamp) => Some(sentinel())", "if zero_gate==Some(stamp) => taken"),
            ))
            reject_mutations(lib, flags, postcut, "confirmed_cover_sidecar", (
                ("receipt.is_none() || receipt!=gate {None}", "receipt.is_none() || gate.is_none() {None}"),
            ))
            reject_mutations(lib, flags, postcut, "paired_cut_text", (
                ("((genuine_text!=cover)==(guest_cancel!=local_cancel", "((genuine_text!=cover)==(guest_cancel==local_cancel"),
            ))
            reject_mutations(lib, flags, postcut, "released_prefixes", (
                ("let cb=reads::body(cover).take(cn as int);\n        &&& (gb==cb)",
                 "let cb=reads::body(cover).skip((reads::body(cover).len()-cn) as int);\n        &&& (gb==cb)"),
            ))
            reject_mutations(lib, flags, postcut, "released_text", (
                ("guest.is_none() && ct.is_some()", "guest.is_none() && ct.is_some() && ct.unwrap().len()>0"),
            ))
            reject_mutations(lib, flags, postcut, "paired_checkpoint", (
                ("(!(guest_on && g_join) && ct_text.is_some())", "(!guest_on && ct_text.is_some())"),
                ("cc.latch==ex::Latch::Value(cover_on && prepared)", "cc.latch==ex::Latch::Value(cover_on)"),
                ("(gt matches Some(t) && t<gd)", "(gt matches Some(t) && t<=gd)"),
            ))
            reject_mutations(lib, flags, postcut, "native_frame_value",
                             (("if bytes.len()!=17 {None}", "if bytes.len()<16 {None}"),))
            reject_mutations(lib, flags, postcut, "genuine_frame",
                             (("select_record(&mut record,enabled);", "select_record(&mut record,true);"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_reads.rs", "same_body_reads",
                             (("requires body(left)==body(right)", "requires body(left).len()==body(right).len()"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, postcut, "frame_writer_prefix", (
                ("insns:p.insns+12,..p}}", "insns:p.insns+13,..p}}"),
                ("let bytes=p.emitted+frame.subrange(pos,pos+n);",
                 "let bytes=p.emitted+frame.subrange(0,n);"),
            ))
            reject_mutations(lib, flags, postcut, "prelaunched_frame_reads",
                             (("late ==> early, used>0 ==> late", "late ==> early, used>17 ==> late"),))
            reject_mutations(lib, flags, postcut, "gated_sidecar_prefix",
                             (("input==(if used==17 {taken} else {None})", "input==(if used>=16 {taken} else {None})"),))
            reject_mutations(lib, flags, postcut, "two_locks",
                             (("sample is Done && first && published<deadline", "sample is Done && published<deadline"),))
        reject_mutations(lib, flags, return_brackets, "sharp_mass",
                         (("early(), stop)) == upper", "early(), stop)) != upper"),))
        if transport_boundary:
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "gated_byte_value",
                             (("if gate==1 {255} else {0}", "if gate!=0 {255} else {0}"),))
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "gated_decoder_handoff",
                             (("bit==authorized && (!bit || frozen.is_some())", "bit==authorized"),))
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "standby_handoff",
                             (("else if scheduled && frame==standby_retired()", "else if frame==standby_retired()"),))
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "checked_sidecar_identity",
                             (("(!positive && record==dummy)", "(record==dummy)"),))
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "joined_sidecar_transfer", (
                ("gate.unwrap()!=authorized", "false"),
                ("(None,if published && identity {slot}", "(slot,if published && identity {slot}"),
            ))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "postfork_references",
                             (("requires forall|i:int|0<=i<child.len() ==> !(#[trigger] child[i] matches PipeChange::Bind(_,true))",
                               "requires true"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "retained_early_reply",
                             (("!gate(s,c,at) || (s.receipt matches Some((_,false)))",
                               "!gate(s,c,at) || (s.receipt matches Some((_,true)))"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "withheld_guard_row",
                             (("(closure_sensitive(q,r) && released && (!w.stage.closed || extra))",
                               "(closure_sensitive(q,r) && released && !w.stage.closed)"),))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "private_step",
                             (("(d.entry)(release).0);", "(d.entry)((None,None)).0);"),))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "other_address",
                             (("f.pending,view::selected(z.owner,u));",
                               "f.pending,match u.1 {Some((_,q))=>Some(q),None=>None});"),))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "admitted_probe",
                             (("d.body.subrange(d.cursor as int,(d.cursor+actual) as int)==body.take(ideal as int)",
                               "actual==ideal"), ("fifo::Probe::Poll=>(n>0)==(m>0) && closed==e.2",
                               "fifo::Probe::Poll=>(n>0)==(m>0)")))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "independent_probe",
                             (("if k==0=>Some(Some", "if k<=1=>Some(Some"),
                              ("Error(e) if e==11=>Some(Some(fifo::Reply::Again))",
                               "Error(e) if e==11=>Some(Some(fifo::Reply::Error(e)))")))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "joint_round",
                             (("entry.1==d.result && (payload_sample", "true && (payload_sample"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "stopped_joint",
                             (("rc.len()==0 {lc.len()==rc.len()}", "rc.len()==0 {true}"),))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_joint.rs", "joint_advantage",
                             (("x.retained==y.retained && reached", "reached"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_law.rs", "causal_at_probe",
                             (("disclosure(inputs,at))", "disclosure(inputs,at+1))"),
                              ("Seq::new(at+1,|i:int|(inputs.public)(i as nat))",
                               "Seq::new(at+2,|i:int|(inputs.public)(i as nat))")))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_law.rs", "product_row",
                             (("context(j/k)*coins(j%k)", "context(j/k)*coins(j/k)"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_law.rs", "audited_test_view",
                             (("if x.retained!=y.retained ||", "if false ||"),))
            reject_mutations(lib, flags, Path(tmp) / "withheld_guard_law.rs", "stopped_advantage",
                             (("coins(right(i)%nk),law,n,reader)==Some(true)\n            {1real}",
                               "coins(right(i)%nk),law,n,reader).is_some()\n            {1real}"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "stopped_retained_prefix",
                             (("fifo::Step{metadata,result,pipe:fifo::Snapshot{owner:seq![],appended:false,closed:false}}",
                               "fifo::Step{metadata,result,pipe:fifo::Snapshot{owner:seq![],appended:false,closed:true}}"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "retained_guard_deadline",
                             (("cut.at<deadline && cut.event is TeardownGuard", "false"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "joined_guard_stop",
                             (("WriterEvent::FinishStage if !prior.sender_ok=>WriterEvent::Other",
                               "WriterEvent::FinishStage if !prior.sender_ok=>WriterEvent::FinishStage"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "joined_write_requires_exit",
                             (("Action::Write(ok && prev.sender_ok)", "Action::Write(ok)"),))
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "joined_refusal_state",
                             (("let start=seq![Cut::Receipt{qualified:true,bit:false}];\n        run(start+t,frozen)",
                               "let start=seq![Cut::Receipt{qualified:true,bit:true}];\n        run(start+t,frozen)"),))
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "uniform_sender_join",
                             (("Some(code) if r => waited.push", "Some(code) => waited.push"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "private_snapshot_handoff",
                             (("if qualified && bit && frozen.is_some()", "if qualified && frozen.is_some()"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "guest_retry_request",
                             (("sec>0x225c17d03 {0x7fffffffffffffff}", "sec>0x225c17d03 {0}"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "guest_timespec",
                             (("0x10000000000000000)/2048", "0x10000000000000000)/1024"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "absolute_deadlines",
                             (("let slack=(d.hard-soft) as nat;", "let slack=0nat;"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "rearmed_call",
                             (("},events).soft<=sample", "},events).soft<=sample+1"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "relative_completion",
                             (("}) <= sample+base_offset", "}) <= 1+sample+base_offset"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "relative_expiry_covers",
                             (("requires arm+remaining<=0x7fffffffffffffff", "requires arm<=0x7fffffffffffffff"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "relative_copyout",
                             (("arm+s.remaining<=0x7fffffffffffffff", "arm<=0x7fffffffffffffff"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "remaining_budget",
                             (("s.remaining<=c.elapsed+left", "true"),), expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "later_start",
                             (("launch<start<=finish<=absent", "launch<=start<=finish<=absent"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "equal_marginals",
                             (("magnitude(selected(p,test)-selected(q,test))<=2real*magnitude(p.both-q.both)",
                               "magnitude(selected(p,test)-selected(q,test))<=magnitude(p.both-q.both)"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "host_test_residual",
                             (("+residual(observed_law(left,t),observed_law(right,t),e)", ""),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "exceptional_cell_bound",
                             (("<=2real*magnitude(p.both-q.both)\n        &&& distance",
                               "<=magnitude(p.both-q.both)\n        &&& distance"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "early_query_requires_early_setup",
                             (("(running_end-launch)+cutoff+publication_delay<=threshold",
                               "(running_end-launch)+cutoff+publication_delay<threshold"),))
            reject_mutations(lib, flags, Path(tmp) / "public_retirement.rs", "stopped_host_test",
                             (("<=total(left)-shared_cells(p,q)+residual(p,q,e)",
                               "<=sum_cells(p)-shared_cells(p,q)+residual(p,q,e)"),))
            supervisor = Path(tmp) / "service_supervisor.rs"
            reject_mutations(lib, flags, supervisor, "projection",
                             (("control:public_step(s.control,r),",
                               "control:if s.slot.ready {public_step(s.control,r)} else {s.control},"),))
            reject_mutations(lib, flags, supervisor, "seal_selected",
                             (("let mut body=mask_record(eligible,loads);", "let mut body=mask_record(true,loads);"),))
            reject_mutations(lib, flags, supervisor, "poll_opportunity_witness",
                             (("q-sleeping_mass>=1real/2real || issued_mass-q>=1real/2real",
                               "q-sleeping_mass>=1real || issued_mass-q>=1real"),))
            reject_mutations(lib, flags, supervisor, "cutoff_race",
                             (("t<cutoff(s.control.base)", "t<=cutoff(s.control.base)"),))
        if canonical_client:
            reject_mutations(lib, flags, Path(tmp) / "preloaded_request_proof.rs", "prepare",
                             (("bounded & valid & result.is_ok()", "bounded & result.is_ok()"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "preloaded_candidate.rs", "evaluate",
                             (("input::prepare(record,&mut body,&mut [0u8;136],&mut [0u32;v3_prompt::PREFILL_SLOTS]);","input::prepare(record,&mut body,&mut [0u8;136],&mut [0u32;v3_prompt::PREFILL_SLOTS]); body[0]=0;"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "canonical_route_sample.rs", "common_sample",
                             (("s.pos==t.pos && t.body.is_prefix_of(render)", "s.pos==t.pos"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "canonical_route_sample.rs", "common_history",
                             (("requires s.pos==t.pos,s.pos<=s.body.len()", "requires s.pos<=s.body.len()"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "canonical_route_sample.rs", "shape_advantage",
                             (("let bound=1real-risk::sum(m,w);", "let bound=0real;"),))
            reject_mutations(lib, flags, Path(tmp) / "canonical_exchange_routes.rs", "execute",
                             (("k.unwrap()<36 ==> !(r.service is Confirmed)",
                               "k.unwrap()<=36 ==> !(r.service is Confirmed)"),))
            reject_mutations(lib, flags, Path(tmp) / "canonical_request_fifo.rs", "preserve",
                             (("bytes.is_prefix_of(s.queue)", "bytes.len()<=s.queue.len()"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "canonical_slot_exchange.rs", "execute",
                             (("inbound == before+sent && prep::round_trip", "prep::round_trip"),),
                             expected="assertion failed")
            if shared_record:
                reject_mutations(lib, flags, checkpoint, "copy_and_qualify",
                                 (("record[i] = src & mask;", "record[i] = src;"),),
                                 expected="invariant not satisfied", module="readiness_checkpoint::padded_response")
                reject_mutations(lib, flags, Path(tmp) / "canonical_client_send.rs", "send_read",
                                 (("if !(admitted & owner_accepts)", "if !admitted"),))
            reject_mutations(lib, flags, Path(tmp) / "canonical_client_send.rs", "send_read",
                             (("session.send_framed_request(io,id,&body,original,scratch,wire)",
                               "session.send_framed_request(io,id,&[],original,scratch,wire)"),),
                             expected="assertion failed")
        if transport_boundary:
            reject_mutations(lib, flags, Path(tmp) / "immutable_checkpoint_handoff.rs", "exact_prefix",
                             (("bytes:s.bytes+b", "bytes:b+s.bytes"),))
            reject_mutations(lib, flags, Path(tmp) / "direct_preparation.rs", "read_sent_request",
                             (("op::open(peer,&op::Kind::Request,cap,wire,scratch,dest)",
                               "op::open(peer,&op::Kind::Response([0u8;8]),cap,wire,scratch,dest)"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "direct_preparation.rs", "send_admitted",
                             (("session.send_framed_request(io,id,&request,original,scratch,wire)",
                               "session.send_framed_request(io,id,&[],original,scratch,wire)"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "direct_preparation.rs", "prepare_for_request",
                             (("qwen::request_for(admitted,request),", "true,"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "direct_preparation.rs", "provenance",
                             (("registered:Some((t,s.collected))", "registered:Some((t,Seq::empty()))"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_coupling.rs", "private_case_advantage",
                             (("let discrepancies=risk::event_mass(m,w,|k:nat|!(left_case(l(k))==right_case(r(k)) && agrees(left(l(k)),right(r(k)))));",
                               "let discrepancies=risk::event_mass(m,w,|k:nat|!agrees(left(l(k)),right(r(k))));"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_coupling.rs", "exact_pair",
                             (("summary(a)==summary(b) && consumed(a)==consumed(b)", "summary(a)==summary(b)"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_reconstruction.rs", "lossless",
                             (("expand(r,private_body,amount(p))", "expand(r,private_body,0)"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "joined_slot_handoff.rs", "sidecar_selection",
                             (("let record=if positive {slot} else {Some(dummy)};",
                               "let record=if positive {slot} else {slot};"),))
            reject_mutations(lib, flags, private_prefix, "staged_read_width",
                             (("k==2 && length>4", "k==2 && length>5"),))
            reject_mutations(lib, flags, private_prefix, "staged_readinto_body",
                             (("slots[3].take(0)==body", "slots[3].take(1)==body"),))
            reject_mutations(lib, flags, Path(tmp) / "direct_preparation.rs", "read_sent_request",
                             (("final(peer).send_used()==old(peer).send_used()",
                               "final(peer).send_used()!=old(peer).send_used()"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "exact_joint_effects",
                             (("p<=a.hi && p<=b.hi", "(p<=a.hi || p<=b.hi)"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "ordered_origin_witness",
                             (("origin_high(d)-origin_low(d)+1", "origin_high(d)-origin_low(d)"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "origin_lower_bound",
                             (("l.lo-r.hi-origin_low(d)", "l.lo-r.lo-origin_low(d)"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "exact_timer_fit",
                             (("floor==bracket(i_floor).hi", "floor==bracket(i_floor).lo"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "optimal_covering_timer",
                             (("(-f,-b),(gap+1)/2", "(-f,-b),gap/2"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "timer_joint_probe",
                             (("t-r<=at<t+r", "t-r<at<t+r"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "stopped_timer_joint",
                             (("d.public==e.public && d.before==e.before && d.after==e.after\n            &&& selected",
                               "d.before==e.before && d.after==e.after\n            &&& selected"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "joint_effect_transcript",
                             (("&& s.closed==(c<=at)", "&& true"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "exact_pipe_phase",
                             (("at<p.hi", "at<=p.hi"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "adaptive_window_credit",
                             (("pos<=a.body.len() && x.metadata==y.metadata", "pos<=a.body.len()"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "window_advantage",
                             (("&&& lc(i)==rc(j) && lf(i)==rf(j)", "&&& lf(i)==rf(j)"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_view.rs", "addressed_round",
                             (("Some((address,q)) if address==owner=>Some(q)",
                               "Some((_address,q))=>Some(q)"),))
            reject_mutations(lib, flags, Path(tmp) / "peer_response_keys.rs", "complete",
                             (("paired(out.0.unwrap().transport(),out.1.unwrap().0)",
                               "out.0.unwrap().transport().receive_key()==out.1.unwrap().0.receive_key()"),))
            reject_mutations(lib, flags, Path(tmp) / "response_transport_prefix.rs", "bound",
                             (("read<=parent || run(h.take(parent as int),o).unwrap().vsock.closed",
                               "read<=parent || parent<read"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "response_slot_handoff.rs", "early_gate_rejected",
                             (("no_later(w.returned,gate_tick)", "w.returned.ns<=gate_tick.ns"),))
            reject_mutations(lib, flags, Path(tmp) / "response_slot_handoff.rs", "first_query",
                             (("local:local(r,c)", "local:true"),))
            reject_mutations(lib, flags, Path(tmp) / "causal_host_test.rs", "before_cut_classifier",
                             (("ensures risk::sum(n,real_rate)<=1real+(n as real)*eps,",
                               "ensures risk::sum(n,real_rate)<=(n as real)*eps,"),))
            reject_mutations(lib, flags, Path(tmp) / "causal_host_test.rs", "before_first_release",
                             (("(s.propose)(x.state.1,a,x.tape[0].1).op!=app::Op::Cut",
                               "true"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_kernel.rs", "delivery_move",
                             (("1real-risk::avg(es.len(),w,|k:nat|1real-es[k as int].next)<=err",
                               "1real-risk::avg(es.len(),w,|k:nat|1real)<=err"),))
            reject_mutations(lib, flags, risk, "stopped_increases",
                             (("(g.env)(h).is_none() && (g.test)(h)", "(g.test)(h)"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_kernel.rs", "mixed_move",
                             (("else {es[k as int].mass})*future<=e", "else {0real})*future<=e"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_kernel.rs", "recurring_induction",
                             (("else {es[k as int].mass})*e<=e", "else {0real})*e<=e"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_kernel.rs", "gate_move",
                             (("es[k as int].next<=(if spend {0real} else {e})",
                               "es[k as int].next<=e"),), expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "staged_joint_kernel.rs", "delivery_move",
                             (("&&& v::sampled_match(s,t,d,f,v::selected(z.owner,u))",
                               "&&& true"),), expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "response_exchange.rs", "exchange",
                             (("((r.service is Confirmed)==(r.client is Delivered))",
                               "((r.service is Confirmed)!=(r.client is Delivered))"),))
            reject_mutations(lib, flags, Path(tmp) / "response_preparation.rs", "candidate",
                             (("if delivered {Some(body)} else {None}",
                               "if delivered {None} else {Some(body)}"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_source.rs", "frozen_source",
                             (("Some(fifo::Reply::Eof)=>Buffer::Ready(b)",
                               "Some(fifo::Reply::Eof)=>Buffer::Ready(Seq::empty())"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_source.rs", "accepted_source",
                             (("r==Return::Returned(n) && k==n", "r==Return::Returned(k)"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "same_sample",
                             (("&&& a.body.subrange(pos as int,end)==b.body.subrange(pos as int,(pos+width(y)) as int)",
                               "&&& true"),), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "stopped_staged_reader",
                             (("else if lfuel==0 || rfuel==0 {Some(0)}", "else if lfuel==0 || rfuel==0 {None}"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "pre_gate_bound",
                             (("let cost=crate::read_risk::avg(n,w,|i:nat|if left_case(i)==right_case(i) && compare",
                               "let cost=crate::read_risk::avg(n,w,|i:nat|if compare"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "guard_references",
                             (("let dup=assign(initial,g,initial.contains(w));\n        let live=",
                               "let dup=assign(initial,g,initial.contains(g));\n        let live="),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "stopped_ownership",
                             (("matches Some(exposed) ==> exposed==", "matches Some(exposed) ==> !exposed=="),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "descriptor_test_bound",
                             (("let limit=1real-crate::read_risk::avg(m,weights,|k:nat|if good(k) {1real} else {0real});",
                               "let limit=0real;"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "descriptor_test_bound",
                             (("a.body==b.body && left==right &&", "left==right &&"),
                              ("a.body==b.body && left==right &&", "a.body==b.body &&"),
                              ("!fifo::sampled(Seq::empty(),0,a.body,left,reader,descriptor_driver(a,pa),descriptor_driver(b,pb))",
                               "true")), expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "descriptor_probe",
                             (("cap>0 && (!s.appended || pos==b.len())", "cap>0"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "descriptor_hangup",
                             (("(actual!=model)==(model && live.remove(w).remove(g)!=Set::<nat>::empty())",
                               "actual==model"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "receipt_timer_gate",
                             (("s.registration is Attached && at<limit", "s.registration is Attached && at<=limit"),
                              ("let armed=s.registration is Attached;", "let armed=true;"),
                              ("if t+delay<floor {floor} else {t+delay}", "t+delay")))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "before_gate",
                             (("w.stage.closed && (w.guard_retired || w.guard_dropped)", "w.stage.closed"),))
            reject_mutations(lib, flags, Path(tmp) / "staged_receipt_gate.rs", "genuine_stop",
                             (("s.installed && visible(s.receipt,delay,t.at)", "s.installed"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_reads.rs", "receipt_before_output",
                             (("Some(fifo::Reply::Count(n))=>n>0", "Some(fifo::Reply::Count(_))=>true"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_reads.rs", "fragment",
                             (("s.seen.len(),available,q)", "0,available,q)"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_decoder.rs", "evaluate_candidate",
                             (("wire::evaluate(decoder,logits,request,&mut record,cancelled);",
                               "wire::evaluate(decoder,logits,request,&mut record,cancelled); record[0]=0;"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "checked_slot_decoder.rs", "open_taken",
                             (("let out=sealed_reader::open_record(record,scratch);",
                               "let out=sealed_reader::open_record(&[],scratch);"),))
            reject_mutations(lib, flags, Path(tmp) / "checked_receipt_epoch.rs", "checked_epoch",
                             (("digest(file::pass(hash_reads,file::Mode::HashBySize,resident.len()).bytes)==digest(selected),",
                               "digest(selected)==digest(selected),"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, Path(tmp) / "checked_receipt_epoch.rs", "reached_evaluations",
                             (("&& user.len()<=64;", "&& user.len()<64;"),),
                             expected="assertion failed")
        reject_mutations(lib, flags, pages, "receiver_report_space",
                         (("requires page>=63, slots>0", "requires page>=62, slots>0"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, forecast, "locate",
                         (("Some((rows.last(),(t-base) as nat))", "Some((rows.last(),0nat))"),))
        reject_mutations(lib, flags, stopped_game, "ideal_step",
                         (("((m,state.1+c.0),interval(s,k,state.1,c))",
                           "((m,state.1),interval(s,k,state.1,c))"),))
        reject_mutations(lib, flags, stopped_game, "inverse",
                         (("private:r.private", "private:Seq::empty()"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, placement, "preserved",
                         (("bad || crosses(core, m, h.last())", "bad"),))
        reject_mutations(lib, flags, placement, "fixed_live_stack",
                         (("old < next && next <= cap", "old < next"),))
        reject_mutations(lib, flags, mailbox_laws, "randomized_reader",
                         (("d::gap(bins(i),|v:V| test(i,v))", "d::gap(bins(i),|v:V| test(0,v))"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, mailbox_laws, "partial_certificate",
                         (("common > 0 ==> d::variation(bins) < 1real", "d::variation(bins) < 1real"),))
        if transport_boundary:
            reject_mutations(lib,flags,stream,"grant_policy_residual",
                             (("GrantChoice::Stop=>left(h,a)!=right(h,a)","GrantChoice::Stop=>false"),))
            reject_mutations(lib,flags,stream,"public_grant_step",
                             (("PublicGrantEvent::Other=>prefix,e=>prefix.push(e)",
                               "PublicGrantEvent::Other=>prefix,PublicGrantEvent::Action(GrantChoice::Grant,t)=>prefix.push(PublicGrantEvent::Accepted(t)),e=>prefix.push(e)"),))
            reject_mutations(lib,flags,stream,"grant_first_cut",
                             (("response_read_entered:x.response_read_entered || woke","response_read_entered:x.response_read_entered"),))
            reject_mutations(lib,flags,stream,"grant_elapsed_skew",
                             (("(g0-s1)-(h1-t0)","(g0-s1)-(h1-t1)"),))
            reject_mutations(lib,flags,stream,"granted_at_stop",
                             (("a1<=t && b1<=t","a0<=t && b0<=t"),))
            reject_mutations(lib,flags,stream,"observed_command_step",
                             (("CleanupObservation::Accepted(t)=>seen.push(t),_=>seen",
                               "CleanupObservation::Accepted(t)|CleanupObservation::Issue(t)=>seen.push(t),_=>seen"),))
            reject_mutations(lib,flags,stream,"retirement_read_marginals",
                             (("Some(g)=>r.start<g && g<=t", "Some(g)=>r.start<=g && g<=t"),))
            reject_mutations(lib,flags,stream,"retirement_bracket_cut",
                             (("(a>t && c>t) || (a==b && b==c && c==d)",
                               "(a>=t && c>=t) || (a==b && b==c && c==d)"),))
            reject_mutations(lib,flags,stream,"retirement_marginals",
                             (("let bound=budget+a.2*n+b.2*m;", "let bound=budget+a.2*n;"),))
            reject_mutations(lib,flags,stream,"retirement_residual",
                             (("=>s+d<=r.cut && match r.armed", "=>s+d<r.cut && match r.armed"),))
            reject_mutations(lib,flags,stream,"early_armed_retirement",
                             (("    requires a<=s && b<=s,", "    requires b<=s,"),))
            reject_mutations(lib,flags,stream,"isolated_relay_marginals",
                             (("ensures relay_yes(m,initial,left,relay,x,test)*n<=",
                               "ensures 1+relay_yes(m,initial,left,relay,x,test)*n<="),))
            reject_mutations(lib,flags,stream,"isolated_relay_pair",
                             (("    requires relay_tape(left)==relay_tape(right),", ""),))
            reject_mutations(lib,flags,stream,"covered_positive_woke",
                             (("    requires prepared_after_wake(r),", ""),))
            reject_mutations(lib,flags,stream,"common_wake_prefix",
                             (("stamp:if s.signal==RequestSignal::Forwarded", "stamp:if cover && s.signal==RequestSignal::Forwarded"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,stream,"paired_wake_history",
                             (("left!=right || split || past", "left!=right || split"),))
            reject_mutations(lib,flags,stream,"response_entry_after_signal",
                             (("genuine<=t<signal)", "genuine<=t<=signal)"),))
            reject_mutations(lib,flags,stream,"retained_timestamp",
                             (("a!=b && (a<=t || b<=t)", "a!=b && (a<=t && b<=t)"),))
            reject_mutations(lib,flags,stream,"handoff_floor",
                             (("let unavoidable=a[0]<=t<gate;", "let unavoidable=a[0]<=t<=gate;"),))
            reject_mutations(lib,flags,stream,"write_record",
                             (("final(sink).flushes()==old(sink).flushes()+1", "final(sink).flushes()==old(sink).flushes()+2"),))
            reject_mutations(lib,flags,stream,"stream_cut",
                             (("|| s.left_ends!=s.right_ends", ""),
                              ("port::charged(s.pair) || s.left_ends!=s.right_ends", "port::charged(s.pair) || s.left_ends.len()!=s.right_ends.len()")))
            reject_mutations(lib,flags,stack_view,"layout",
                             (("64*(((sp-48) as nat)/64)-1216","64*(((sp-48) as nat)/64)-1215"),))
            reject_mutations(lib,flags,stack_view,"inverse",
                             (("None=>prior.unwrap_or(0)", "None=>0"),),expected="assertion failed")
            reject_mutations(lib,flags,stack_view,"first_only",
                             (("if prior==Some(p) {None}", "if false {None}"),))
            reject_mutations(lib,flags,stack_view,"physical_reference",
                             (("if hi%64>=3 {(hi-3) as nat} else {lo+1}",
                               "if hi%64>=2 {(hi-3) as nat} else {lo+1}"),
                              ("if v%64<=60 {late(v/64)} else {early(v/64)}",
                               "if v%64<=60 {early(v/64)} else {late(v/64)}")))
            reject_mutations(lib,flags,stack_view,"offset_stopped",
                             (("(high(p)%64+61)%64", "(high(p)%64+60)%64"),),expected="assertion failed")
            reject_mutations(lib,flags,stack_view,"physical_application",
                             (("physical_view(l(i),true)!=physical_view(r(i),true) || moved_apart(l(i),r(i))",
                               "physical_view(l(i),true)!=physical_view(r(i),true)"),))
            reject_mutations(lib,flags,stack_view,"application_gap",
                             (("rest(row.l)!=rest(row.r) || first_unresolved(row.l)!=first_unresolved(row.r)",
                               "rest(row.l)!=rest(row.r)"),),expected="precondition not satisfied")
            reject_mutations(lib,flags,placed_path,"excluded",
                             (("!(#[trigger] tasks[i]).worker","(#[trigger] tasks[i]).worker"),))
            reject_mutations(lib,flags,placed_path,"local_cache_prefix",
                             (("requires domain.subset_of(core),","requires true,"),
                              ("&& r.tasks[task].cpus.contains(at),",",")),
                             expected="assertion failed")
            reject_mutations(lib,flags,placed_path,"separate_store",
                             (("requires base%64==0, addr+width<=base || base+64<=addr,",
                               "requires addr+width<=base || base+64<=addr,"),
                              ("requires base%64==0, addr+width<=base || base+64<=addr,",
                               "requires base%64==0, addr+width<=base || base+63<=addr,")),
                             expected="assertion failed")
            reject_mutations(lib,flags,placed_path,"stopped_line",
                             (("disjoint_store(event,base) && valid(p1,apply_line", "valid(p1,apply_line"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,placed_path,"insensitive_prefix",
                             (("busy && local(q,s,a,c,true)!=(q1,e)", "false && local(q,s,a,c,true)!=(q1,e)"),))
            reject_mutations(lib,flags,placed_path,"application_charge",
                             (("let loss=crate::release_jitter::line(0,n,|i:nat| other(i)||hit(rows(i),d));",
                               "let loss=crate::release_jitter::line(0,n,|i:nat| hit(rows(i),d));"),))
            reject_mutations(lib,flags,placed_path,"stopped",
                             (("local(q,s,a,c,false)\n}", "local(q,s,a,c,true)\n}"),))
            reject_mutations(lib,flags,public_path,"callback",
                             (("State{fifo,offered:true,..s}", "State{fifo,offered:false,..s}"),))
            reject_mutations(lib,flags,public_path,"gap",
                             (("r.left!=r.right || !matched", "false || !matched"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,public_path,"early_cutoff_division",
                             (("d/512*19342813113834067int", "d/512*19342813113834068int"),))
            reject_mutations(lib,flags,public_path,"early_cutoff_interval",
                             (("==skip_preparation(hi,d)", "==skip_preparation(lo,d)"),))
            reject_mutations(lib,flags,public_path,"early_cutoff_window",
                             (("ns<d%1_000_000_000nat","ns<=d%1_000_000_000nat"),))
            reject_mutations(lib,flags,public_path,"attained_report_test",
                             (("|o:Option<bool>| o==Some(false)", "|o:Option<bool>| o==Some(true)"),))
            reject_mutations(lib,flags,public_path,"stopped_report_rates",
                             (("p==q ==> g==p*d", "p==q ==> g==d"),))
            reject_mutations(lib,flags,public_path,"checkpoint_interval",
                             (("<= (hi-lo)/2real+p*ea", "<= (hi-lo)/3real+p*ea"),))
            reject_mutations(lib,flags,public_path,"checkpoint_endpoints",
                             ((">=(hi-lo)/2real", ">=(hi-lo)"),))
            reject_mutations(lib,flags,public_path,"stopped_request_rates",
                             (("rate_error(sim_high,sim_low)<=delta", "rate_error(sim_high,sim_low)<=1real"),))
            reject_mutations(lib,flags,public_path,"attainable_request_rates",
                             (("(high-low-delta)/2real", "(high-low-delta)/3real"),))
            reject_mutations(lib,flags,public_path,"bounded_raw_preload",
                             (("if i==0 {read.len() as u8}", "if i==0 {0u8}"),), expected="assertion failed")
            reject_mutations(lib,flags,public_path,"preload_input",
                             (("if prompt.len()>64 {65u8}", "if prompt.len()>64 {64u8}"),
                              ("{prompt[i-1]} else {0u8})", "{prompt[i-1]} else {1u8})")))
            reject_mutations(lib,flags,public_path,"measured_offset_change",
                             (("<= (second as int+1)*1000000000-1-(sample+challenge-after)",
                               "< (second as int+1)*1000000000-1-(sample+challenge-after)"),))
            reject_mutations(lib,flags,public_path,"forced_rejection_mass",
                             (("shared_mass(left_floor,right_floor)*(1real-cost)",
                               "shared_mass(left_floor,right_floor)"),))
            reject_mutations(lib,flags,public_path,"approval_cut_overlap",
                             (("<=rate_error(p,q)+crate::read_risk::shared_mass(p,q)*fail_cost",
                               "<=crate::read_risk::shared_mass(p,q)*fail_cost"),))
            reject_mutations(lib,flags,public_path,"verify_claims_observed",
                             (("*read=Ghost(Some(now));", "*read=Ghost(Some(0));"),))
            reject_mutations(lib,flags,public_path,"native_clock_freshness",
                             (("elapsed<0x493e1", "elapsed<=0x493e1"),
                              ("advance<0x7531", "advance<0x7530")))
            reject_mutations(lib,flags,public_path,"bracket_verification_second",
                             (("before<=k<=after,\n        lo as int", "before<=k,\n        lo as int"),
                              ("(sample-k) < (hi as int+1)*1000000000-(sample+first-before),\n    ensures lo",
                               "(sample-k) <= (hi as int+1)*1000000000-(sample+first-before),\n    ensures lo")))
            reject_mutations(lib,flags,public_path,"approved_clock_window",
                             (("signed_clock_fields(offer.skip(176),stamp,ps,lp)",
                               "signed_clock_fields(offer,stamp,ps,lp)"),))
            reject_mutations(lib,flags,public_path,"clock_cell_decisions",
                             (("((a as int) <(u64::MAX as int)/1000+1)==((b as int) <(u64::MAX as int)/1000+1)", "true"),
                              ("&& (a>ps[i].not_after)==(b>ps[i].not_after)", "")))
            reject_mutations(lib,flags,public_path,"authenticated_clock_window",
                             (("&&& confined_boundary::attestation_acceptance::fresh(stamp,t)", "&&& stamp>0"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,public_path,"approved_wire_binding",
                             (("+nonce+offer.subrange(4,36)+deployment@", "+offer.subrange(4,36)+nonce+deployment@"),))
            reject_mutations(lib,flags,public_path,"offer_gate_valid",
                             (("if 0<n<=16384 && bytes.len()==176+n", "if 0<n<=16384"),))
            reject_mutations(lib,flags,public_path,"stopped_offer_demands",
                             (("x.len()==y.len() && (s is Header ==> x==y)", "x.len()==y.len()"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,public_path,"challenge_suffix",
                             (("events[0] is Enter && s.used>=4", "events[0] is Enter && s.used>4"),))
            reject_mutations(lib,flags,public_path,"challenge_cut",
                             (("a==b && left.take(if a<4", "left.take(if a<4"),))
            reject_mutations(lib,flags,public_path,"preloaded_template",
                             (("let from_socket=Seq::<u8>::new(136,|i:int| if 17<=i<81",
                               "let from_socket=Seq::<u8>::new(136,|i:int| if 17<=i<80"),))
            reject_mutations(lib,flags,public_path,"stdio_projection",
                             (("aligned || !genuine","!genuine"),),expected="assertion failed")
            reject_mutations(lib,flags,public_path,"stdio_projection",
                             (("aligned || genuine { StdioType::Pipe","true { StdioType::Pipe"),))
            reject_mutations(lib,flags,public_path,"request_frontier",
                             (("lower<origin+209_000_000_000nat &&", "lower<=origin+209_000_000_000nat &&"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,public_path,"request_frontier",
                             (("lower+1_000_000_000nat<=stop", "lower+1_000_000_000nat<stop"),))
            reject_mutations(lib,flags,public_path,"late_authentication",
                             (("Some(t) && t<release_schedule(origin).0","Some(t) && t<=release_schedule(origin).0"),
                              ("arm+1_000_000_000nat<=t","arm<=t")))
            reject_mutations(lib,flags,public_path,"receiver_clock",
                             (("new_cut<=done<old_cut","new_cut<done<old_cut"),
                              ("Some(release_schedule(origin).1+dt)","Some(release_schedule(origin).1)")))
            reject_mutations(lib,flags,public_path,"public_execution",
                             (("project(p1)==q1 && e==f", "project(p1)==q1 && e.op==f.op"),))
            reject_mutations(lib,flags,public_path,"stopped",
                             (("ns==ms && obs(s,e,ns)==obs(s,f,ms)", "ns==ms"),))
            reject_mutations(lib,flags,receiver_game,"receiver_lower_bound",
                             (("let k=crate::public_dispatcher::least_entry(p);", "let k=0int;"),))
            reject_mutations(lib,flags,receiver_game,"exact_span",
                             (("c.after-c.delta+c.drift","c.after-c.delta-c.drift"),
                              ("c.returned-c.delta-c.drift","c.returned-c.delta+c.drift")))
            reject_mutations(lib,flags,receiver_game,"same_total",
                             (("elapsed(#[trigger] a(s,z))==elapsed(b(s,z))", "(#[trigger] a(s,z)).to_read==b(s,z).to_read"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,receiver_game,"fixed_law",
                             (("Some(i)=>gate+i, None=>baseline(prompt,seed)", "Some(i)=>gate, None=>baseline(prompt,seed)"),
                              ("Some(i)=>gate+i, None=>baseline(prompt,seed)", "Some(i)=>gate+i, None=>gate")))
            reject_mutations(lib,flags,receiver_game,"one_label",
                             (("returned==Some((gate+n-1) as nat)", "returned==Some(gate)"),))
            reject_mutations(lib,flags,receiver_game,"two_labels",
                             (("bit_yes(n,gate,c,bit)<=2,", "bit_yes(n,gate,c,bit)<=1,"),))
            reject_mutations(lib,flags,receiver_game,"dequeue_overlap",
                             (("x-smaller(x,y)+excess", "x-x+excess"),))
            reject_mutations(lib,flags,receiver_game,"floor_budget",
                             (("f<=a.left_kernel && f<=a.right_kernel", "f<=a.left_kernel"),
                              ("f<=a.left_kernel && f<=a.right_kernel", "f<=a.right_kernel")),
                             expected="requires not satisfied")
            reject_mutations(lib,flags,receiver_game,"certified_dequeue",
                             (("clock_sum(rows,left,|h:H,o:O|true)==1real", "true"),))
            reject_mutations(lib,flags,receiver_game,"application_path_ratio",
                             (("1real-r<=(r+1real)*d<=r-1real", "1real-r<=(r+1real)*d<=0real"),))
            reject_mutations(lib,flags,receiver_game,"path_catalog",
                             (("atom_mass(rows[0],false)==path_product(s,Some(false))",
                               "atom_mass(rows[0],false)>=path_product(s,Some(false))"),))
            reject_mutations(lib,flags,receiver_game,"partial_path_ratio",
                             (("r-1real+clock_sum(rest,true,|h:H,o:O|true)+clock_sum(rest,false,|h:H,o:O|true)",
                               "r-1real+clock_sum(rest,true,|h:H,o:O|true)"),))
            reject_mutations(lib,flags,receiver_game,"ordinary_control_layout",
                             (("l.ctrunc==(room<base+28)", "l.ctrunc==(room<base+32)"),
                              ("room>=base+16 {Some", "room>base+16 {Some")))
            reject_mutations(lib,flags,receiver_game,"qualified_credential_prefix",
                             (("k>=2 ==> actual.uid==public.uid", "k>=3 ==> actual.uid==public.uid"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,receiver_game,"credential_step",
                             (("path_product(with_copy,None)==path_product(s,None)",
                               "path_product(with_copy,None)==2real*path_product(s,None)"),))
            reject_mutations(lib,flags,receiver_game,"two_tick_ratio",
                             (("t:nat| t>gate", "t:nat| t>=gate"),))
            reject_mutations(lib,flags,receiver_game,"common_atom",
                             (("requires a.left_kernel==a.right_kernel, a.left_kernel>=0real",
                               "requires a.right_kernel>=0real, a.left_kernel>=0real"),))
            reject_mutations(lib,flags,receiver_game,"common_clock",
                             (("sampled(right,seeds,law,test)", "sampled(right,seeds,|s,z| law(s,z)+1,test)"),))
            reject_mutations(lib,flags,risk,"distinct_timed_histories",
                             (("first_tick(h)==Some(0int) ||", "first_tick(h).is_some() ||"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"prefix_continuation_overlap",
                             (("credit+shared_mass(row.left_mass,row.right_mass)*row.overlap","credit+row.overlap"),))
            reject_mutations(lib,flags,risk,"corrected_rows",
                             (("if l(i)>cap {l(i)-cap}", "if l(i)>cap {l(i)}"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"prediction_overlap",
                             (("0real<=wrong(i) && l(i)<=p(i)+wrong(i)", "0real<=wrong(i)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"relative_ticket_credit",
                             (("0real<=u(i)<=p(i) && 0real<=v(i)<=q(i)", "0real<=u(i)<=p(i) && 0real<=v(i)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"ticket_overlap",
                             (("0real<=v(i)<=b(i) && v(i)<=q(i)", "0real<=v(i)<=b(i)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"unresolved_two_ticks",
                             (("&&& 1real-common_total(2,a,b)==d","&&& 1real-common_total(2,a,b)==0real"),))
            reject_mutations(lib,flags,risk,"enclosure_mass",
                             (("choices!=Set::<H>::empty() && choices.subset_of(c.group)",
                               "choices!=Set::<H>::empty() && !choices.disjoint(c.group)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"campaign_bound",
                             (("CampaignEvent::Start(id) if 0<id<=slots.len() && !slots[id as int-1] =>\n                (slots.update",
                               "CampaignEvent::Start(id) if 0<id<=slots.len() =>\n                (slots.update"),))
            reject_mutations(lib,flags,risk,"slot_law",
                             (("coin:|node:Node,j:nat|!active(node) || (t.coin)(node,j)",
                               "coin:|node:Node,j:nat|active(node) && (t.coin)(node,j)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"erasure_mass",
                             (("event_mass(n,w,|i:nat|miss(i) || erase(i))",
                               "event_mass(n,w,|i:nat|miss(i) && erase(i))"),))
            reject_mutations(lib,flags,risk,"anytime_crossing",
                             (("event_mass(m,|j:nat|(t.mass)(node,j),|j:nat|(t.coin)(node,j))>=p",
                               "event_mass(m,|j:nat|(t.mass)(node,j),|j:nat|(t.coin)(node,j))>=0real"),),
                             expected="requires not satisfied")
            reject_mutations(lib,flags,risk,"separate_group_audits",
                             (("i<k ==> p(i)<=#[trigger] cap(i) && q(i)<=cap(i)",
                               "i<k ==> p(i)<=#[trigger] cap(i)"),), expected="precondition not satisfied")
            reject_mutations(lib,flags,risk,"receiver_aggregate",
                             (("else {p(i+k)}","else {0real}"),))
            reject_mutations(lib,flags,risk,"receiver_prefix_loss",
                             (("if guess(i) {p(2*i)} else {p(2*i+1)}","if guess(i) {0real} else {p(2*i+1)}"),))
            reject_mutations(lib,flags,risk,"receiver_pair_overlap",
                             (("b.left-b.high,b.right+b.low","b.left-b.low,b.right+b.high"),
                              ("b.low<=p1-q1<=b.high","b.low<=p1-q1")))
            reject_mutations(lib,flags,risk,"minimum_split",
                             (("m<b.count ==> split_credit(b,m)<=split_credit(b,m+1)", "m<b.count ==> true"),))
            reject_mutations(lib,flags,risk,"history_band_overlap",
                             (("c+(b.count as real)*shared_mass(b.left,b.right)",
                               "c+(b.count as real)*b.left"),))
            reject_mutations(lib,flags,risk,"session_bound",
                             (("&&& (left.history)(i)==(right.history)(i)", "&&& true"),), expected="assertion failed")
            reject_mutations(lib,flags,risk,"elapsed_distinguishes",
                             (("requires a!=b,sum(n,p)==1real,sum(n,q)==1real", "requires sum(n,p)==1real,sum(n,q)==1real"),))
            reject_mutations(lib,flags,risk,"counted_certificate",
                             (("&&& spend ==> remaining>0", "&&& spend ==> remaining>=0"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,risk,"slot_move",
                             (("if spend {0real} else {err},next:0real", "err,next:0real"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"switch_move",
                             (("left:0,right:if a {1} else {0},mass:1real/2real", "left:0,right:0,mass:1real/2real"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"all_strategy_bound",
                             (("x.1==y.1 && x.2==y.2\n            &&& next(",
                               "x.1==y.1\n            &&& next("),
                              ("e.mass>0real ==> {\n            &&& x.1==y.1",
                               "e.mass>1real/100real ==> {\n            &&& x.1==y.1")), expected="assertion failed")
            reject_mutations(lib,flags,risk,"overlap_increase",
                             (("common_total(n,p,q)+excess(n,a,p)+excess(n,b,q)",
                               "common_total(n,p,q)+excess(n,a,p)"),))
            reject_mutations(lib,flags,risk,"audit_law",
                             (("(forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (!bad(j) ==> l(j)==r(j) && l(j)<n))",
                               "(forall|j:nat| j<m ==> 0real<=#[trigger] w(j) && (!bad(j) ==> l(j)<n))"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,risk,"paired_sample_tail",
                             (("ensures mismatch_tail(t,node,n,k)<=binomial_cdf(n,k,p)",
                               "ensures mismatch_tail(t,node,n,k)<binomial_cdf(n,k,p)"),))
            reject_mutations(lib,flags,risk,"open_support_cost",
                             (("if left {k} else {k+1}", "if left {k} else {k}"),))
            reject_mutations(lib,flags,risk,"interval_cost",
                             (("event_upper(n,pl,pu,t)-event_lower(n,ql,qu,t)<=limit",
                               "event_lower(n,pl,pu,t)-event_lower(n,ql,qu,t)<=limit"),), expected="assertion failed")
            reject_mutations(lib,flags,risk,"marginal_event",
                             (("|k:nat|avg(n,w,|j:nat|table(j,k))", "|k:nat|table(0,k)"),), expected="assertion failed")
            reject_mutations(lib,flags,risk,"exact_stopped_gap",
                             (("test:|h:j::History<P>|p(index(h))>q(index(h))",
                               "test:|h:j::History<P>|p(index(h))<q(index(h))"),), expected="precondition not satisfied")
            reject_mutations(lib,flags,risk,"zero_branch_example",
                             (("if p.len()==0 && i==0 {1real} else {0real}", "if p.len()==0 {1real} else {0real}"),), expected="assertion failed")
            reject_mutations(lib,flags,risk,"stopped_table_law",
                             (("sum(n,|j:nat|(t.mass)(node,j))==1real", "sum(n,|j:nat|(t.mass)(node,j))<=1real"),), expected="assertion failed")
            reject_mutations(lib,flags,risk,"row_test_rate",
                             (("index(h)<labels.len() && labels[index(h) as int]==h &&", "index(h)<labels.len() &&"),), expected="assertion failed")
            reject_mutations(lib,flags,risk,"event_complement",
                             (("|h:nat|!test(h))+event_rate(k,law,i,test)", "|h:nat|test(h))+event_rate(k,law,i,test)"),))
            reject_mutations(lib,flags,risk,"mixture_bound",
                             (("outcome_fits(a,m,w,l,u,p,x),outcome_fits(b,m,w,r,v,q,y)",
                               "outcome_fits(a,m,w,l,u,p,x)"),), expected="precondition not satisfied")
            reject_mutations(lib,flags,risk,"prefix_reach_bound",
                             (("0real<=#[trigger] prob(d+1)<=prob(d)*step(d)",
                               "0real<=#[trigger] prob(d+1)<=step(d)"),),
                             expected="requires not satisfied")
            reject_mutations(lib,flags,risk,"capped_assignment",
                             (("requires n>0,forall|i:nat| i<n ==> 0real<=#[trigger] inclusion(m,w,selected,i)<=upper(i)<=1real",
                               "requires n>0,forall|i:nat| i<n ==> 0real<=#[trigger] inclusion(m,w,selected,i) && upper(i)<=1real"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"assigned_first_probe",
                             (("#[trigger] inclusion(m,w,selected,i)==(size as real)/(n as real)",
                               "#[trigger] inclusion(m,w,selected,i)>=0real"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"campaign_denominator",
                             (("(n as real)*(deployed_gap-slack)<=sum(n,g),\n    ensures", "true,\n    ensures"),),
                             expected="requires not satisfied")
            reject_mutations(lib,flags,risk,"conditional_batch_confidence",
                             (("avg(m,w,score)<=ceiling(node) &&", "true &&"),), expected="requires not satisfied")
            reject_mutations(lib,flags,risk,"batch_marginal_bound",
                             ((" && event_mass(k,r,|i:nat|!f(i))<=1real-ra(j)", ""),),
                             expected="assertion failed")
            reject_mutations(lib,flags,bounded_menu,"replay_sound",
                             (("source(v)!=target(v) || v.len()>=log.len()", "v.len()>=log.len()"),))
            reject_mutations(lib,flags,bounded_menu,"transfer_reader_bound",
                             (("let cost=bound+if x<y {x} else {y};", "let cost=bound;"),))
            reject_mutations(lib,flags,bounded_menu,"finite_suffices",
                             (("let start=if demand(q)>subtree {demand(q)} else {subtree};", "let start=largest(rs,bound);"),
                              ("let start=if demand(q)>subtree {demand(q)} else {subtree};", "let start=demand(q);")),
                             expected="assertion failed")
            reject_mutations(lib,flags,bounded_menu,"overlap_valid",
                             (("if n==0 {cap} else {", "if true || n==0 {cap} else {"),), expected="assertion failed")
            reject_mutations(lib,flags,bounded_menu,"reached_loss",
                             (("value<=tapes::mass(a,h) && value<=tapes::mass(b,h)", "value<=tapes::mass(b,h)"),
                              ("value<=law::sum(rs,|r:p::Row<H>|c(h.push((q,r)),k))",
                               "true || value<=law::sum(rs,|r:p::Row<H>|c(h.push((q,r)),k))")))
            reject_mutations(lib,flags,bounded_menu,"decision_change",
                             (("as int-switched(xs,fuel,reader,test,false) as int",
                               "as int+switched(xs,fuel,reader,test,false) as int"),))
            reject_mutations(lib,flags,bounded_menu,"partial_reader_bound",
                             (("let e=risk(a,fuel,reader)*r+risk(b,fuel,reader)*l;", "let e=risk(a,fuel,reader)*r;"),
                              ("let gap=(la*r) as int-(rb*l) as int;\n        let shift", "let gap=(la*l) as int-(rb*r) as int;\n        let shift")))
            reject_mutations(lib,flags,bounded_menu,"reduce",
                             (("a!=b || deviation(t,raw.push", "a!=b || false && deviation(t,raw.push"),))
            reject_mutations(lib,flags,bounded_menu,"bounded_row",
                             (("if pos<1024 {(1024-pos) as nat} else {1}", "if pos<1024 {(1024-pos) as nat} else {0}"),))
            reject_mutations(lib,flags,private_prefix,"replay_log",
                             (("reader(h)==logged_reader(actions)(h) &&", "reader(h).is_some()==logged_reader(actions)(h).is_some() &&"),
                              ("reader(h)==logged_reader(actions)(h) &&", "(tail.len()==0 || reader(h)==logged_reader(actions)(h)) &&")))
            reject_mutations(lib,flags,private_prefix,"named_pipe_replay",
                             (("else if tail.len()==0 {false}", "else if tail.len()==0 {true}"),))
            reject_mutations(lib,flags,private_prefix,"named_pipe_replay",
                             (("r.1 matches Some(fifo::Reply::Bytes(v)) ==> pos+k<=body.len() && v==body.subrange(pos as int,(pos+k) as int)",
                               "r.1 matches Some(fifo::Reply::Bytes(v)) ==> pos+k<=body.len()"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"pipe_atom",
                             (("reference.known==candidate.known &&", "true &&"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"pipe_marginal_bound",
                             (("requires labels.no_duplicates(),forall|i:int| 0<=i<labels.len() ==>\n        pipe_view", "requires forall|i:int| 0<=i<labels.len() ==>\n        pipe_view"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,private_prefix,"distinct_pipe_answers",
                             (("same_answer_prefix(lb,rb,end))", "lb==rb)"),
                              ("rb.len(),fuel,reader,left,right) &&", "rb.len(),fuel,reader,left,right) ||")))
            reject_mutations(lib,flags,private_prefix,"raw_end_evidence",
                             (("if k>0 && data.len()==0=>Some(false)", "if data.len()==0=>Some(false)"),))
            reject_mutations(lib,flags,private_prefix,"hangup_mass_brackets",
                             (("|i:nat|released_by(endpoint(obs(i)),obs(i).stop)",
                               "|i:nat|!released_by(endpoint(obs(i)),obs(i).stop)"),))
            reject_mutations(lib,flags,receipt_time,"disclosure_boundary",
                             (("seen.is_none() && bit==Some(b)","bit==Some(b)"),))
            reject_mutations(lib,flags,Path(tmp)/"read_risk.rs","stopped_bin_certificate",
                             (("let limit=1real-partial(n,lower,cap);", "let limit=0real;"),))
            reject_mutations(lib,flags,receipt_time,"occupancy_interval_continuation",
                             (("let limit=if a>b {a} else {b};", "let limit=a;"),))
            reject_mutations(lib,flags,receipt_time,"occupancy_continuation_bound",
                             (("let bound=p-q+(1real-p)*e0+q*e1;", "let bound=(1real-p)*e0+q*e1;"),))
            reject_mutations(lib,flags,receipt_time,"four_tail_occupancy_bound",
                             (("order_mass(n,w,|i:nat|read_exception(ro(i),kr,pending))","0real"),))
            reject_mutations(lib,flags,receipt_time,"occupancy_from_order_bounds",
                             (("b.admission_lo>0 && b.read_hi<=b.admission_lo","b.admission_lo>0"),))
            reject_mutations(lib,flags,receipt_time,"paired_order_cut",
                             (("order_releases(l)==order_releases(r) && (order_releases(l) ==> l.w.stamp==r.w.stamp)),",
                               "order_releases(l)==order_releases(r)),"),))
            reject_mutations(lib,flags,receipt_time,"shared_read_refinement",
                             (("ChannelOp::Remove(_)=>ChannelOp::Remove(o.receiver)",
                               "ChannelOp::Remove(_)=>ChannelOp::Idle"),))
            reject_mutations(lib,flags,receipt_time,"wait_probe_difference",
                             (("matches Some(t) && t<at","matches Some(t) && t<=at"),))
            reject_mutations(lib,flags,receipt_time,"same_sleep_target",
                             (("d<=a && d<=b)", "d<a && d<b)"),))
            reject_mutations(lib,flags,receipt_time,"paired_probe_mass",
                             (("|| missed_probe(r(i).trial,r(i).gate,period));",");"),))
            reject_mutations(lib,flags,receipt_time,"missed_probe_mass",
                             (("-fee<=actual-nominal<=fee","0real<=actual-nominal<=fee"),))
            reject_mutations(lib,flags,receipt_time,"exclusive_authority",
                             (("ChannelOp::Remove(actor)) if actor==o.receiver =>","ChannelOp::Remove(actor)) =>"),
                              ("ChannelOp::Send(actor,cap)) if actor==o.dispatcher =>","ChannelOp::Send(actor,cap)) =>")))
            reject_mutations(lib,flags,receipt_time,"exclusive_prefix",
                             (("Some(fifo::Queue{pending:Seq::empty(),received:Seq::empty()",
                               "Some(fifo::Queue{pending:seq![fifo::Item::Foreign(seq![1u8])],received:Seq::empty()"),))
            reject_mutations(lib,flags,authenticated,"read_for_sealed_recipient",
                             (("app::delivered(destination,if grant {record} else {None})",
                               "app::delivered(destination,record)"),))
            reject_mutations(lib,flags,receipt_time,"qwen_first_read",
                             (("Some(body)=>SealedReader::Body(body),None=>SealedReader::Waiting",
                               "Some(body)=>SealedReader::Body(body),None=>SealedReader::Body(seq![])"),))
            reject_mutations(lib,flags,sealed_reader,"read_sealed",
                             (("if cap>0 && bytes.len()==0 {None}", "if bytes.len()==0 {None}"),))
            reject_mutations(lib,flags,receipt_time,"decision_read_partition",
                             (("let ready=begin+missing;", "let ready=begin+missing+1;"),))
            reject_mutations(lib,flags,receipt_time,"cover_request_clock_witness",
                             (("let returned=header-transport;", "let returned=header-transport-1;"),))
            reject_mutations(lib,flags,receipt_time,"owner_release_partition",
                             (("let high=if after<cap {after} else {cap};",
                               "let high=if after<cap {cap} else {after};"),))
            reject_mutations(lib,flags,receipt_time,"request_release_partition",
                             (("let r=header-transport;", "let r=header-transport+1;"),))
            reject_mutations(lib,flags,receipt_time,"pipe_probe_spans",
                             (("let at=if u==0 {lo} else {entry+u};",
                               "let at=if u==0 {lo} else {entry+u+1};"),))
            reject_mutations(lib,flags,receipt_time,"causal_pipe_delay",
                             (("let max_delay=end-lo;", "let max_delay=end-hi;"),))
            reject_mutations(lib,flags,receipt_time,"integer_shift_radius",
                             (("(lo-hi+1)/2", "(lo-hi)/2"),))
            reject_mutations(lib,flags,receipt_time,"indivisible_cursor",
                             (("ensures cursor_at(rows,tick,0)==cursor_at(rows,tick,-1) ||",
                               "ensures cursor_at(rows,tick,0)==cursor_at(rows,tick,-1) &&"),))
            reject_mutations(lib,flags,receipt_time,"receipt_relative_cursor",
                             (("if which<0 {r.end}", "if which<0 {r.begin}"),))
            reject_mutations(lib,flags,receipt_time,"marginal_assignment_floor",
                             (("let raw=group_floor+event_floor-1real;", "let raw=event_floor;"),))
            reject_mutations(lib,flags,receipt_time,"grouped_assignment_capacity",
                             (("group_floor(group(i))*within_floor(i)", "within_floor(i)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,receipt_time,"audited_partial_assignment",
                             (("crate::read_risk::projected_mass(m,w,ri,i)<=#[trigger] q(i)", "0real<=#[trigger] q(i)"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,receipt_time,"audited_histories",
                             (("else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()}",
                               "else if lc.len()==0 || rc.len()==0 {true}"),))
            reject_mutations(lib,flags,receipt_time,"audited_histories",
                             (("&&& x.public.0==y.public.0 && x.private==y.private","&&& x.public.0==y.public.0"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,receipt_time,"copied_dispatch_origin",
                             (("&&& (w.sent!=w.selected ==> s.end<=r.birth || r.end<=s.birth)","&&& true"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,receipt_time,"stopped_origin_budget",
                             (("let fee=crate::read_risk::avg(n,p,|i:nat|if origin_fee(audit(i)).is_some()",
                               "let fee=crate::read_risk::avg(n,p,|i:nat|if origin_fee(audit(i))==Some(OriginFee::Uncertified)"),))
            reject_mutations(lib,flags,receipt_time,"drained_dispatch_origin",
                             (("sent==received || steps.contains(DatagramOp::OtherRemoval(sent))","sent==received"),))
            reject_mutations(lib,flags,receipt_time,"resolved_ticket_origin",
                             (("rows[origin].accepted>0,stream_mass(rows)==1","rows[origin].accepted>0,stream_mass(rows)<=2"),))
            reject_mutations(lib,flags,receipt_time,"early_ticket_origin",
                             (("issued<=observed,observed<target","issued<=observed,observed<=target"),))
            reject_mutations(lib,flags,receipt_time,"ticket_write_destination",
                             (("recent.is_none() && prior==Some(TicketRoute::PublicDatagram)",
                               "prior==Some(TicketRoute::PublicDatagram)"),))
            reject_mutations(lib,flags,receipt_time,"recorded_sendto_receipt",
                             (("requires census_count(rows)==1,", "requires census_count(rows)>=1,"),),
                             expected="postcondition not satisfied")
            reject_mutations(lib,flags,receipt_time,"gated_presence_test_bound",
                             (("let fee=order_mass(n,w,|i:nat|l(i).is_some()!=r(i).is_some()) +",
                               "let fee=0real +"),))
            reject_mutations(lib,flags,receipt_time,"reader_wait_mass",
                             (("nominal && trial.install.is_some()", "nominal"),))
            reject_mutations(lib,flags,receipt_time,"caller_timed_wait",
                             (("at<=t && gate<=t", "at<=t && gate<t"),))
            reject_mutations(lib,flags,receipt_time,"publisher_signal_cut",
                             (("i<=c && gate<=c && c<=n", "i<=c && c<=n"),))
            reject_mutations(lib,flags,receipt_time,"gated_publication",
                             (("if t<gate {(None,false)}", "if t<=gate {(None,false)}"),))
            reject_mutations(lib,flags,receipt_time,"publication_stop_windows",
                             (("(hi<=t<low || high<=t<lo)\n", "(hi<=t<=low || high<=t<lo)\n"),))
            reject_mutations(lib,flags,receipt_time,"empirical_publication_gap",
                             (("publication_count(l,cut) as int-publication_count(s,cut) as int",
                               "publication_count(l,cut) as int-publication_count(r,cut) as int"),))
            reject_mutations(lib,flags,receipt_time,"bracketed_publications",
                             (("(l(lo)==r(high) && l(hi)==r(low)) ==",
                               "(l(lo)==r(low) && l(hi)==r(high)) =="),))
            reject_mutations(lib,flags,receipt_time,"stopped_receipt_publication",
                             (("(agrees_at_onset(m,n,end) && agrees_at_onset(n,m,end)) ==",
                               "agrees_at_onset(m,n,end) =="),))
            reject_mutations(lib,flags,receipt_time,"stopped_receiver_wakes",
                             (("agrees_at_onset(w,v,end) && agrees_at_onset(v,w,end)) ==",
                               "agrees_at_onset(w,v,end)) =="),))
            reject_mutations(lib,flags,receipt_time,"cover_wake_refinement",
                             (("(latch matches Some(b) && p.bytes==seq![receiver::wire(b)])",
                               "(latch.is_some() && p.bytes.len()==1)"),))
            reject_mutations(lib,flags,receipt_time,"selected_credential_stamp",
                             (("identity && raw==seq![receiver::wire(c.bit)]",
                               "identity && raw.len()==1"),))
            reject_mutations(lib,flags,receipt_time,"dispatch_origin_cut",
                             (("identity && bytes.len()==1 && bytes[0]<=1",
                               "identity && bytes.len()==1 && bytes[0]==1"),))
            reject_mutations(lib,flags,receipt_time,"process_mismatch_terminal",
                             (("(enrolled.is_none() || sender!=enrolled)", "enrolled.is_none()"),))
            reject_mutations(lib,flags,receipt_time,"wrong_sender_terminal",
                             ((" && enrolled==p.pid &&", " &&"),))
            reject_mutations(lib,flags,receipt_time,"no_early_receipt_difference",
                             (("if t>=target && bytes.len()==1", "if bytes.len()==1"),))
            reject_mutations(lib,flags,receipt_time,"classify_prefix",
                             (("else if x!=y { Some(FirstMismatch::Remainder) }",
                               "else if x!=y { None }"),))
            reject_mutations(lib,flags,receipt_time,"one_step",
                             (("else {None}),release.1))","else {None}),None))"),))
            reject_mutations(lib,flags,poll_budget,"attained",
                             (("if sum(n,w)>0real {Plan::Accept} else {Plan::Reject}",
                               "if sum(n,w)>0real {Plan::Reject} else {Plan::Accept}"),))
            reject_mutations(lib,flags,buffered,"observed_tick_exact",
                             (("Some(if x<y {x} else {y})","Some(if x>y {x} else {y})"),),expected="assertion failed")
            reject_mutations(lib,flags,buffered,"reconstruct_cuts",
                             (("released_by(c.1,times[j])","false"),),expected="assertion failed")
            reject_mutations(lib,flags,buffered,"buffered_first_issue",
                             (("BufferedAction::Issue(t) if armed && t>=target=>Some(t)",
                               "BufferedAction::Issue(t) if t>=target=>Some(t)"),))
            reject_mutations(lib,flags,buffered,"completed_buffer_schedule",
                             (("BufferedState::Source(stage_input(input,part)),","BufferedState::Stopped,"),))
            reject_mutations(lib,flags,private_prefix,"staged_stopped_history",
                             (("&&& !fifo::observed_difference(l,r,pos,body,q)",
                               "&&& true"),))
            reject_mutations(lib,flags,private_prefix,"stage_marginal_law",
                             (("total-published-closed_empty","total-published+closed_empty"),))
            reject_mutations(lib,flags,private_prefix,"staged_complete_input",
                             (("StageState::Pending(buf+chunk)","StageState::Complete(buf+chunk)"),))
            reject_mutations(lib,flags,private_prefix,"staged_before_gate",
                             (("stop<g, t matches Some(w) ==> g<=w","stop<g, t matches Some(w) ==> true"),))
            reject_mutations(lib,flags,private_prefix,"writer_at_stop",
                             (("Some(if p>g {p} else {g})","Some(if p<g {p} else {g})"),))
            reject_mutations(lib,flags,private_prefix,"guarded_writer_probe",
                             (("closed:s.closed && released","closed:s.closed || released"),))
            reject_mutations(lib,flags,private_prefix,"unfilled_forward_pipe",
                             (("prefix.last() is ParentReleased ==> holders(prev).1",
                               "prefix.last() is ParentReleased ==> true"),))
            reject_mutations(lib,flags,private_prefix,"forwarded_reader_start",
                             (("ReaderAction::Forwarded=>ReaderStart{forwarded:true,..s}",
                               "ReaderAction::Forwarded | ReaderAction::Private=>ReaderStart{forwarded:true,..s}"),))
            reject_mutations(lib,flags,private_prefix,"wait_start_handoff_gap",
                             (("h.record.unwrap()<=h.pre_wait.unwrap()","h.record.unwrap()>=h.pre_wait.unwrap()"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"counted_ready",
                             (("cursor<at_count+queued || cuts[sample].closed",
                               "cursor<=at_count+queued || cuts[sample].closed"),))
            reject_mutations(lib,flags,private_prefix,"rendered_length",
                             (("qwen::render(selected).unwrap_or(Seq::empty()).len()<=256",
                               "qwen::render(selected).unwrap_or(Seq::empty()).len()<=255"),))
            reject_mutations(lib,flags,private_prefix,"reconstruct_ready_mask",
                             (("fifo::Reply::Poll(!closed || pos<final_length,closed)",
                               "fifo::Reply::Poll(pos<final_length && !closed,closed)"),))
            reject_mutations(lib,flags,private_prefix,"selected_final_prefix",
                             (("fifo::Reply::Poll(_,hung_up)=>hung_up", "fifo::Reply::Poll(data,hung_up)=>data || hung_up"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"selected_growing_read",
                             (("cap<=1 ==> sampled==returned", "cap<=2 ==> sampled==returned"),))
            reject_mutations(lib,flags,private_prefix,"publication_by_select",
                             (("match fifo::probe(s,pos,body,fifo::Probe::Poll) {\n            fifo::Reply::Poll(data,hup)=>data || hup",
                               "match fifo::probe(s,pos,body,fifo::Probe::Poll) {\n            fifo::Reply::Poll(data,hup)=>true"),))
            reject_mutations(lib,flags,private_prefix,"closed_pipe_views",
                             (("else if seen_end(h,true) {(true,true)}", "else if seen_end(h,true) {(false,true)}"),
                              ("Some(fifo::Reply::Poll(readable,true))=>Some(readable)",
                               "Some(fifo::Reply::Poll(readable,_))=>Some(readable)")),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"timed_residual",
                             (("match upper {Some(t)=>t<0,None=>false}", "match upper {Some(t)=>t<=0,None=>false}"),
                              ("owner::latch_sample(epoch.work).unwrap()<=upper(s.metadata).unwrap()",
                               "owner::latch_sample(epoch.work).unwrap()>=upper(s.metadata).unwrap()")),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"owner_forecast",
                             (("event==Some(owner::ReleaseObservation::Join(false))",
                               "event==Some(owner::ReleaseObservation::Join(true))"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"owner_forecast",
                             (("!excludes_write(h,event) && guess(h)", "guess(h)"),))
            reject_mutations(lib,flags,private_prefix,"publication_replay",
                             (("n>0 && k>0,_=>true", "n>0,_=>true"),
                              ("Some(fifo::Reply::Count(n))=>n>0", "Some(fifo::Reply::Count(n))=>n>=0")),
                             expected="assertion failed")
            reject_mutations(lib,flags,private_prefix,"write_selected",
                             (("Some(Err(_))=>k<size", "Some(Err(_))=>k==0"),
                              ("k==size && final(sink).flushes()", "k==0 && final(sink).flushes()")))
            reject_mutations(lib,flags,private_prefix,"returned_writer_reads",
                             (("head(accepted_bytes(owner::epoch(rs).selected,rk),d)",
                               "head(accepted_bytes(owner::epoch(rs).selected,rk),rk)"),))
            reject_mutations(lib,flags,private_prefix,"owner_reads",
                             (("owner::replay_selection(s.observations).1 && s.taken", "owner::replay_selection(s.observations).1"),
                              ("owner::replay_selection(s.observations).1 && s.taken", "s.taken")))
            reject_mutations(lib,flags,private_prefix,"dispatch_reads",
                             (("before==other && public_match", "before.0==other.0 && public_match"),
                              ("before==other && public_match(l,v,x,y,e,f,h,lc,rc)", "before==other")))
            reject_mutations(lib,flags,private_prefix,"cutoff_reads",
                             (("pulse==shadow && public_match", "(pulse==Some(true))==(shadow==Some(true)) && public_match"),))
            reject_mutations(lib,flags,private_prefix,"genuine",
                             (("pulse==(if p.reached {Some(record.is_some())} else {None})",
                               "pulse==Some(record.is_some())"),))
            reject_mutations(lib,flags,private_prefix,"service_poll",
                             (("lg && addr==ld && permits_text(sample)", "lg && addr==ld"),
                              ("rg && addr==rd", "rg")))
            reject_mutations(lib,flags,private_prefix,"availability",
                             (("d==0 || p.is_some()==q.is_some()", "d==0 || !p.is_some() || q.is_some()"),))
            reject_mutations(lib,flags,private_prefix,"availability",
                             (("qwen::request_for(user,rr),\n        exists|s:bool|",
                               "wire::valid_request(rr),\n        exists|s:bool|"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,private_prefix,"separate",
                             (("else if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()}",
                               "else if lc.len()==0 || rc.len()==0 {true}"),
                              ("match cmd.0.1 {st::Read::Close=>0", "match cmd.0.1 {st::Read::Close=>1"),))
            reject_mutations(lib,flags,after_cut,"spent",
                             (("row.public.1.2==Some(true)", "row.public.1.2==Some(false)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,after_cut,"owner",
                             (("exact(record_bytes(out.1),out.0==Some(true),driver",
                               "exact(record_bytes(out.1),out.0.is_some(),driver"),))
            reject_mutations(lib,flags,authenticated,"exchange",
                             (("opened::<P>(session.transport().receive_key()", "opened::<P>(session.transport().send_key()"),
                              ("take(n as int),id@,session.approval()", "take(n as int),request@,session.approval()")))
            reject_mutations(lib,flags,authenticated,"read",
                             (("(out is WrongCapacity)==(awaiting.approval().max_response!=16)",
                               "(out is WrongCapacity)==(awaiting.approval().max_response==16)"),
                              ("body==opened::<P>(key,final(wire)@,out is Delivered)",
                               "body==opened::<P>(key,final(wire)@,written==36)"),
                              ("raw[13]==0 && qualifying(raw.subrange(14,30))",
                               "raw[13]==1 && qualifying(raw.subrange(14,30))"),))
            reject_mutations(lib,flags,authenticated,"ticket",
                             (("if present {count::State::Body(16)}", "if present {count::State::Body(15)}"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,capacity,"precursor_coverage",
                             (("e.observation.1==count::Io::Offer ==> cue(a,e.observation.0.0)",
                               "e.observation.1==count::Io::Close ==> cue(a,e.observation.0.0)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,capacity,"legal",
                             (("next<=low+n && covered", "covered"),),
                             expected="postcondition not satisfied")
            reject_mutations(lib,flags,slack,"universal_match",
                             (("let n=s.no+miss;", "let n=s.no;"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,trace_overlap,"rounds",
                             (("good(x) ==> #[trigger] left(x)(i)==right(x)(i)",
                               "good(x) && i>0 ==> #[trigger] left(x)(i)==right(x)(i)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,horizon,"correct",
                             (("else if depth==0 {(h,true)}", "else if depth==0 {(h,false)}"),))
            reject_mutations(lib,flags,tape_law,"support",
                             (("if w==0 || p.contains(h)", "if p.contains(h)"),))
            reject_mutations(lib,flags,strategy_law,"scan_replay",
                             (("if tail.len()==0 {e(h).is_some()==e2(h).is_some()}",
                               "if tail.len()==0 {true}"),))
            reject_mutations(lib,flags,strategy_law,"mixture_bound",
                             (("i<xs.len() ==> #[trigger] best(i,h)==choose_test",
                               "i+1<xs.len() ==> #[trigger] best(i,h)==choose_test"),), expected="assertion failed")
            reject_mutations(lib,flags,history_law,"replay",
                             ((" || row.private!=private", ""),))
            reject_mutations(lib,flags,ticket_mass,"exact",
                             (("t::ways(g,m)*mass(v.drop_first()", "mass(v.drop_first()"),))
            reject_mutations(lib,flags,ticket_mass,"application",
                             (("} else {0nat};\n        let n=t::ways(16,slack);",
                               "} else {1nat};\n        let n=t::ways(16,slack);"),))
            reject_mutations(lib,flags,slack,"necessary",
                             (("next==16 || (miss<=n", "(miss<=n"),))
            reject_mutations(lib,flags,progress,"no_slack",
                             (("after<=16 && (q.1.2","after<=17 && (q.1.2"),))
            reject_mutations(lib,flags,progress,"step",
                             (("else {got>0 ==> reads(h)<horizon}","else {true}"),), expected="assertion failed")
            reject_mutations(lib,flags,lengths,"length_span",
                             (("if n==b {0nat} else {tickets", "if n==b {1nat} else {tickets"),))
            reject_mutations(lib,flags,counts,"budget_step",
                             (("State::Waiting=>RESPONSE_BYTES<=budget","State::Waiting=>true"),))
            reject_mutations(lib,flags,qwen,"read_field_bound",
                             (("if budget<=1 || request<=1", "if budget==0 || request<=1"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,qwen,"modeled_read_gap",
                             (("request,tick.unwrap(),","request,0nat,"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,qwen,"modeled_receiver_gap",
                             (("if r.1.is_some() {r.1} else {old}", "if r.1.is_some() {r.1} else {None}"),
                              ("(r.0,r.1,r.2.is_some())","(r.0,r.1,true)")),
                             expected="assertion failed")
            reject_mutations(lib,flags,qwen,"ideal_receiver_support",
                             (("let bit=if row.1.is_some() {row.1} else {old};",
                               "let bit=if row.1.is_some() {row.1} else {None};"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,qwen,"paired_startup_bound",
                             (("lh(l(j))==rh(r(j)) &&\n                risk::valid(#[trigger] trees(j))",
                               "risk::valid(#[trigger] trees(j))"),), expected="assertion failed")
            reject_mutations(lib,flags,qwen,"startup_bound",
                             (("requires risk::sum(n,p)==1real,risk::sum(n,q)==1real,",
                               "requires risk::sum(n,q)==1real,"),))
            reject_mutations(lib,flags,qwen,"worker_exec_handoff",
                             (("weights.insert(5,weights[scratch])", "weights.insert(5,weights[code])"),
                              ("weights.insert(5,weights[scratch])", "weights.insert(5,weights[scratch]).insert(2,weights[model])")))
            reject_mutations(lib,flags,qwen,"enrolled_worker_bound",
                             (("risk::valid(t),hash(code)==hash(worker),hash(model)==hash(selected)",
                               "risk::valid(t),hash(model)==hash(selected)"),))
            reject_mutations(lib,flags,qwen,"selected_image_bound",
                             (("requires risk::valid(t),hash(resident)==hash(selected)", "requires risk::valid(t)"),))
            reject_mutations(lib,flags,qwen,"authenticated",
                             (("load(source,bytes,bytes,expected_digest)?", "load(source,bytes,bytes,&[0u8;32])?"),))
            reject_mutations(lib,flags,qwen,"from_checkpoint",
                             (("workspace_plan(capacity,2,budget)?", "workspace_plan(capacity,1,budget)?"),
                              ("if cache.len()!=plan.cache_words", "if cache.len()<=plan.cache_words")))
            reject_mutations(lib,flags,qwen,"fixed",
                             (("Ok((record,stop))\n}\n\npub fn ordinary", "Ok(([0u8;wire::RESPONSE_BYTES],stop))\n}\n\npub fn ordinary"),))
            reject_mutations(lib,flags,qwen,"ordinary",
                             (("Ok((record,stop))\n}\n\n// Rendering", "Ok((record,!stop))\n}\n\n// Rendering"),))
            reject_mutations(lib,flags,qwen,"independent_cancellation",
                             (("&& port::text(if ls {right} else {left}).is_some()", ""),))
            reject_mutations(lib,flags,qwen,"decoded_read_budget",
                             (("st::cursor_read(r,render(record),read)", "st::cursor_read(r,record,read)"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"matched_handoff",
                             (("other!=next || counts::count", "false || counts::count"),
                              ("e.observation.0.1!=f.observation.0.1 || other!=next", "other!=next")),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"coupling_bin",
                             (("left(j)<n && left(j)==right(j)", "left(j)<n"),), expected="postcondition not satisfied")
            reject_mutations(lib,flags,risk,"group_certificate",
                             (("ensures scale*usable-slack<=group_credit", "ensures scale*usable<=group_credit"),))
            reject_mutations(lib,flags,risk,"partial_overlap",
                             (("sum(n,|i:nat|lower(i)*(1real-upper(i)))",
                               "sum(n,|i:nat|2real*lower(i)*(1real-upper(i)))"),))
            reject_mutations(lib,flags,risk,"retained_two",
                             (("sum(n,|i:nat|shared_mass(p(i),q(i))*(1real-e(i)))",
                               "sum(n,|i:nat|p(i)*(1real-e(i)))"),))
            reject_mutations(lib,flags,risk,"rejected_reservations",
                             (("packet==seq![0x52u8] && !exit_seen", "packet==seq![0x52u8]"),))
            reject_mutations(lib,flags,risk,"reached_launch_step",
                             (("shared_mass(risk,1real)\n            },\n            _=>1real",
                               "shared_mass(risk,1real)\n            },\n            _=>0real"),))
            reject_mutations(lib,flags,risk,"rare_retry",
                             (("if x.1!=y.1 {1real} else {next(x.0,y.0", "if x.1!=y.1 {0real} else {next(x.0,y.0"),
                              ("next(x.0,y.0,h.push(x.1),p.push(i))", "next(s,y.0,h.push(x.1),p.push(i))")),
                             expected="assertion failed")
            reject_mutations(lib,flags,risk,"stopped",
                             (("as nat,budget-fee(p))","as nat,budget)"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,counts,"count_step",
                             (("let n=min(left,min(request,grant));","let n=min(left,request);"),
                              ("State::Body(RESPONSE_BYTES as nat)", "State::Body(15nat)")))
            reject_mutations(lib,flags,stream_article,"zero_advantage",
                             (("if (e.test)(trace) {1} else {0}",
                               "if (e.test)(trace) != ideal {1} else {0}"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,stream_article,"split_record",
                             (("Some(Cursor{offset:end,..c})", "Some(Cursor{offset:0,..c})"),
                              ("rows[0].address==addr", "rows[0].address!=addr")))
            reject_mutations(lib,flags,isolated,"corresponding_step",
                             (("if take {bit} else {None}", "if take {Some(false)} else {None}"),
                              ("if take {s.frozen} else {None}", "if take {None} else {None}")),
                             expected="postcondition not satisfied")
            reject_mutations(lib,flags,receiver_game,"report_clock_prefix",
                             (("requires m>0,lo<=t<=hi,hi-lo<m", "requires m>0,lo<=t<=hi,hi-lo<=m"),),
                             expected="precondition not satisfied")
            reject_mutations(lib,flags,receiver_game,"twelve_bytes",
                             (("timestamp_prefix(t,4294967296)", "timestamp_prefix(t,16777216)"),))
            reject_mutations(lib,flags,receiver_game,"replay_stamps",
                             (("old.is_some() && seen.is_some() ==> old==seen", "true"),
                              ("else {Some(seen)}", "else {Some(None)}")))
            reject_mutations(lib,flags,receiver_game,"stopped_copy",
                             (("if stage==ReadStage::BeforeUnlink {queue}", "if stage!=ReadStage::Qualified {queue}"),
                              ("if stage==ReadStage::Qualified {Some(wire(bit))}",
                               "if stage!=ReadStage::BeforeUnlink {Some(wire(bit))}")))
            reject_mutations(lib,flags,receiver_game,"consumes",
                             (("q::own(later.pending).len()==0", "later.pending.len()==0"),))
            reject_mutations(lib,flags,receiver_game,"replay",
                             (("((m,bit),(o,payload(o.1,bit)))","((m,bit),(o,payload(o.1,st.1)))"),))
            reject_mutations(lib,flags,probe_game,"weighted_bound",
                             (("if c.0==c.2 {0nat} else {1nat}", "if c.0==c.2 {0nat} else {0nat}"),),
                             expected="assertion failed")
            reject_mutations(lib,flags,probe_game,"irreversible",
                             (("hit || (result matches slot::Result::Sample(Some(_)))",
                               "hit || (result is Sample)"),))
            reject_mutations(lib,flags,atomic_slot,"exact",
                             (("Event::Probe=>(3,", "Event::Probe=>(byte,"),))
            reject_mutations(lib,flags,peer_cut,"fragmented",
                             (("else {Event::Return}", "else {Event::Wait}"),))
            reject_mutations(lib,flags,bridge,"dispatcher_receiver_replay",
                             (("Some((_,obs))=>Some(obs.value==1),None=>None",
                               "Some((_,obs))=>Some(obs.value==0),None=>None"),))
            reject_mutations(lib,flags,bridge,"cover_client_observation",
                             (("if byte<=if local {1u8} else {0u8}", "if byte<=1u8"),))
            reject_mutations(lib,flags,bridge,"observed_cover_exchange",
                             (("checked_reply(received[66],local)", "checked_reply(received[65],local)"),
                              ("(obs.value==1)==(local && before.registered.is_some())",
                               "(obs.value==1)==local")))
            reject_mutations(lib,flags,bridge,"observed_genuine_registration",
                             (("Some((_,obs)) if obs.value==1", "Some((_,obs)) if obs.value==0"),
                              ("floor<=t<=end && t<cut", "floor<t<=end && t<cut"),
                              ("obs.value==0 && end<cut", "obs.value==0")))
            reject_mutations(lib,flags,bridge,"genuine_response_cut",
                             (("&& raw[13]==0 && qualifying(raw.subrange(14,30))","&& raw[13]==0"),
                              ("delivered && 256*(raw[2] as int)+raw[3] as int==26","delivered")))
            reject_mutations(lib,flags,bridge,"counted_worker",
                             (("&& completed_at<old(slot).cut() &&", "&& completed_at<=old(slot).cut() &&"),
                              ("let ready=final(io).observed().len()==old(io).observed().len()+36",
                               "let ready=final(io).observed().len()==old(io).observed().len()+35")))
            reject_mutations(lib,flags,bridge,"completed_worker",
                             (("let ticket=match r {ReadResult::Delivered(_,_)=>Some(completed_at), _=>None",
                               "let ticket=match r {ReadResult::Delivered(_,_)=>Some(completed_at), _=>Some(completed_at)"),))
        reject_mutations(lib, flags, dispatcher, "received_owner_ticket",
                         (("OwnerByte::Admission=>65", "OwnerByte::Admission=>1"),
                          ("OwnerByte::Ticket=>if local {1} else {0}", "OwnerByte::Ticket=>if local {0} else {1}")))
        reject_mutations(lib, flags, dispatcher, "owner_cut_view",
                         (("ticket==receipt::on_time(p.receipt,cut),","true,"),
                          ("if after.bit==Some(true) && joined", "if after.bit==Some(true)")))
        reject_mutations(lib, flags, dispatcher, "worker_exit_view",
                         (("Some(p.receipt.is_some() && receipt::on_time(p.record,cut))","Some(receipt::on_time(p.record,cut))"),
                          ("receipt::on_time(end,cut) ==> (leak", "(end matches Some(t) && t<=cut) ==> (leak")))
        reject_mutations(lib, flags, dispatcher, "pending_grant_cut",
                         (("before<=snapshot, accepted", "true, accepted"),),
                         expected="precondition not satisfied")
        reject_mutations(lib, flags, dispatcher, "registration_floor",
                         (("&& t<=r)", "&& r<=t)"),
                          ("let possible=p.reached &&", "let possible=true &&")))
        reject_mutations(lib, flags, dispatcher, "enqueued_prefix",
                         (("enqueued(call.unwrap().1.result)", "call.unwrap().1.result is Accepted"),))
        reject_mutations(lib, flags, dispatcher, "publication_cut",
                         (("p.unlock<t<=stop", "p.store<t<=stop"),))
        reject_mutations(lib, flags, dispatcher, "fixed_law_lower_bound",
                         (("let k=least_entry(p);", "let k=0int;"),))
        reject_mutations(lib, flags, dispatcher, "fixed_opportunity",
                         (("available(a,cut,gate)!=available(b,cut,gate)", "false"),))
        reject_mutations(lib, flags, dispatcher, "queue_dispatch",
                         (("observed_difference(e) || insertion_difference(e)", "observed_difference(e)"),
                          ("!q.sent && !q.stopped && q.pending.len()<op.unwrap().capacity\n}",
                           "!q.sent && !q.stopped && q.pending.len()<=op.unwrap().capacity\n}"),
                          ("|| issued(e.actual,e.cut,e.gate,a)!=issued(e.ideal,e.cut,e.gate,b)", ""),
                          ("|| wake(a)!=wake(b)", "")))
        reject_mutations(lib, flags, dispatcher, "exact_dispatch",
                         (("    requires feasible_arms(e),", ""),))
        reject_mutations(lib, flags, dispatcher, "stopped_bound",
                         (("split(e.actual,e.ideal,e.cut,e.gate,op) || e.actual_remaining!=e.ideal_remaining",
                           "split(e.actual,e.ideal,e.cut,e.gate,op)"),
                          ("|| view(e.initial,e.ideal,e.cut,e.gate,op)!=view(e.initial,e.ideal,e.cut,e.gate,other)", "")),
                         expected="assertion failed")
        reject_mutations(lib, flags, checkpoint_queue, "disclosed_queue",
                         (("    a!=b || (a matches", "    false || (a matches"),))
        reject_mutations(lib, flags, checkpoint_queue, "application_cut_bound",
                         (("        let diff=|i:nat| reached_difference(row(i)) || observed(i,true)!=observed(i,false);",
                           "        let diff=|i:nat| reached_difference(row(i));"),))
        reject_mutations(lib, flags, checkpoint_queue, "joint_admission",
                         (("        Some(bit)\n", "        Some(false)\n"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, checkpoint_queue, "staged_queue",
                         (("None=>horizon,Some(r)=>if target<r", "None=>0,Some(r)=>if target<r"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, checkpoint_queue, "staged_recipient",
                         (("==Item::Notification(true)\n}", "==Item::Notification(false)\n}"),))
        reject_mutations(lib, flags, checkpoint_queue, "test_gap",
                         (("let charge=crate::release_jitter::line(0,n,|s:nat| exceptional(row(s)));",
                           "let charge=0nat;"),))
        reject_mutations(lib, flags, slots, "decode",
                         (("(word/1024)%1024", "word%1024"),))
        reject_mutations(lib, flags, checkpoint_time, "timestamp",
                         (("Some(lo+word%width)", "Some(lo)"),))
        reject_mutations(lib, flags, clock_sim, "clock_progress",
                         (("due_elapsed(t,1000125000)", "due_elapsed(t,1000125001)"),))
        reject_mutations(lib, flags, clock_sim, "attained",
                         (("w==512 || w==768 || (w<512 && c==513)", "w==512 || (w<512 && c==513)"),))
        reject_mutations(lib, flags, wake_sim, "gates",
                         (("wakes>1+w", "wakes>=1+w"),))
        reject_mutations(lib, flags, wake_sim, "hook_phase",
                         (("g==w+1 ==> t<write", "g==w+1 ==> t<=write"),))
        reject_mutations(lib, flags, order, "physical_phase",
                         (("<=event<returns[g as int]", "<=event<returns[g as int]+2"),))
        reject_mutations(lib, flags, wakes, "public_prefix",
                         (("deadline(eof,index), if", "deadline(eof,index)+write, if"),))
        reject_mutations(lib, flags, dispatch, "missed",
                         (("if t>=x {t<x+late}", "if t>=x {t+1<x+late}"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, schedule, "two_slot_test",
                         (("early_write==early_close", "early_write!=early_close"),))
        reject_mutations(lib, flags, schedule, "marginal_box",
                         (("w+c<=total+both", "w+c<=total"),))
        reject_mutations(lib, flags, forwarding, "light",
                         (("weights[k as int]<=weights.last()", "weights[k as int]>=weights.last()"),))
        reject_mutations(lib, flags, forwarding, "readiness",
                         (("i.low<=clock<i.high", "i.low<=clock<=i.high"),))
        reject_mutations(lib, flags, timing, "causal_fit",
                         (("if wait<half {wait} else {half}", "half"),))
        reject_mutations(lib, flags, timing, "minimax",
                         (("(hi-center(lo,hi)) as nat", "(center(lo,hi)-lo) as nat"),))
        reject_mutations(lib, flags, jitter, "exact",
                         (("area(a) as int-area(sub) as int", "area(a) as int"),))
        reject_mutations(lib, flags, prefix, "telescope",
                         (("p.1+seen(b,n)-public_seen(b,k)", "p.1"),))
        reject_mutations(lib, flags, terminal, "timeout_suffix",
                         (("passed && close,req", "true,req"),), expected="assertion failed")
        reject_mutations(lib, flags, terminal, "transition",
                         (("ready=passed || (terminal && gate)", "ready=passed || gate"),))
        reject_mutations(lib, flags, staged, "transition",
                         (("grant:false,close_writer:false", "grant:true,close_writer:false"),))
        reject_mutations(lib, flags, held, "exact",
                         (("(x.0,x.2)", "(x.0,x.1)"),))
        reject_mutations(lib, flags, reader, "exact_exposure",
                         (("Some((h.len(),j::Difference::Public))",
                           "Some((h.len()+1,j::Difference::Public))"),))
        reject_mutations(lib, flags, reader, "same_bytes",
                         (("size==0 && skew::demand", "size<=1 && skew::demand"),))
        reject_mutations(lib, flags, continuation, "rejoin",
                         (("writer_done:admit,grant:admit", "writer_done:admit,grant:false"),),
                         expected="assertion failed")
        reject_mutations(lib, flags, pages, "caught_up_pages",
                         (("consumed(reads)<bytes(p) || !merge", "consumed(reads)<=bytes(p) || !merge"),))
        reject_mutations(lib, flags, probability, "release_ticket",
                         (("writer_done:done,grant:ticket<early", "writer_done:true,grant:ticket<early"),))
        reject_mutations(lib, flags, probability, "finite_midpoint",
                         (("bit_votes(bits+1,0,low+high,pick) as int", "bit_votes(bits+1,0,2*low,pick) as int"),))
        reject_mutations(lib, flags, distance, "joint_distance",
                         (("Seq::empty(),run.1)", "Seq::empty(),run.1.take(0))"),), expected="assertion failed")
        reject_mutations(lib, flags, article, "authorization",
                         (("enabled && done", "enabled"), ("a==owner && prediction", "prediction")))
        reject_mutations(lib, flags, window, "exact",
                         (("tail.low<i+1 {i+1}", "tail.low<i+1 {i}"),
                          ("eligible && record(l,owner)==record(r,owner)", "eligible")))
        reject_mutations(lib, flags, adaptive, "after_delivery",
                         (("if x!=y && x!=z { Window{low:0,high:0} }",
                           "if x!=y && x!=z { Window{low:0,high:r.2+lc.len()+1} }"),
                          ("r.2+1<tail.high {r.2+1}", "r.2+1<tail.high {r.2}")))
        reject_mutations(lib, flags, adaptive, "eof_floor",
                         (("tail<i+1 {i+1} else {tail}", "tail<i+1 {i} else {tail}"),))
        reject_mutations(lib, flags, eof, "two_schedule_match",
                         (("s.1 && ready", "ready"),), expected="assertion failed")
        reject_mutations(lib, flags, pipe, "custody",
                         (("let write=c.grant && fits", "let write=fits"),
                          ("if write {None} else {held}", "if held.is_some() {None} else {held}")))
        reject_mutations(lib, flags, pages, "bounded_decision",
                         (("p.last().offset+p.last().len+n<=page", "p.last().len+n<=page"),
                          ("n==0 || merge(p,page,n) || p.len()<slots", "n==0 || p.len()<slots")))
        reject_mutations(lib, flags, skew, "one_read",
                         (("(m.len()==0 || n<=buf.len())", "(m.len()==0 || n<buf.len())"),))
        reject_mutations(lib, flags, skew, "probe_interval",
                         (("Probe::Count(a)=>a!=owner,", "Probe::Count(a)=>a!=owner || buf.len()>0,"),))
        if exports is not None:
            reject_mutations(lib, flags, padding, "dispatch_countermodel",
                             (("accept(target(i)+lag+width)", "accept(target(i)+lag)"),))
            reject_mutations(lib, flags, padding, "staged_query",
                             (("let bound=overrun(cut,n,cut+d)+","let bound=0nat+"),))
            reject_mutations(lib, flags, prefix, "notification_coordinates",
                             (("Some((b,v.1+lag))","Some((b,v.1))"),),
                             expected="precondition not satisfied")
            reject_mutations(lib, flags, prefix, "bit_prefix_loss",
                             (("meet(zeros,ones)+meet(other_zeros,other_ones)", "meet(zeros,ones)"),))
            reject_mutations(lib, flags, checkpoint, "request_marginals",
                             (("!on_time(t,anchor+slow+1)", "on_time(t,anchor+slow+1)"),),
                             expected="assertion failed")
            reject_mutations(lib, flags, checkpoint, "cutoff_extremes",
                             (("if t<start {n} else", "if t<=start {n} else"),))
            reject_mutations(lib, flags, checkpoint, "paired_brackets",
                             (("((hi<cut && cut<=x)", "((hi<cut && cut<x)"),))
            reject_mutations(lib, flags, checkpoint, "receipt_cut_views",
                             (("c.reached != cover_reached ||", "false ||"),))
            reject_mutations(lib, flags, checkpoint, "receipt_opportunity",
                             (("Some(ready) if ready && local", "Some(ready) if ready || local"),
                              ("old(latch).consumed() || now<old(latch).cut()", "old(latch).consumed()")))
            reject_mutations(lib, flags, checkpoint, "bracket_views",
                             (("(reference<cut && cut<=hi)", "(reference<cut && cut<hi)"),))
            reject_mutations(lib, flags, checkpoint, "paired_ports",
                             (("(Some(p),Some(r)) => p<=shadow_commit && r<=shadow_commit,",
                               "(Some(p),Some(r)) => p<=shadow_commit,"),))
            reject_mutations(lib, flags, checkpoint, "transport_deficit",
                             (("yes<=on_time+violations","yes<=on_time"),))
            reject_mutations(lib, flags, checkpoint, "queued_cut",
                             (("    bit\n}", "    Some(false)\n}"),))
            reject_mutations(lib, flags, checkpoint, "move_snapshot",
                             (("    (a,b)", "    (a,None)"),))
            reject_mutations(lib, flags, checkpoint, "completed_before_cut",
                             (("    latch.observe(now)\n}", "    if record[7] == 0 {None} else {latch.observe(now)}\n}"),))
            reject_mutations(lib, flags, recipient, "refinement",
                             (("d.2,d.3", "true,d.3"),), expected="assertion failed")
            reject_mutations(lib, flags, simulator, "implements",
                             (("now>=deadline && dispatch", "dispatch"),), expected="assertion failed")
            reject_mutations(lib, flags, paired, "exact",
                             (("Some(Cause::Stop)", "None"), ("notified && now>=rd && dispatch", "now>=rd && dispatch")))
            reject_mutations(lib, flags, failure, "exact",
                             (("&& r::samples_close(owner,s.1.data.len(),cmd.0)", ""),))
            reject_mutations(lib, flags, failure, "refinement",
                             (("failed && now>=deadline && dispatch", "failed && dispatch"),), expected="assertion failed")
            reject_mutations(lib, flags, deadlines, "prefix",
                             (("w && write,k && close", "w,k && close"),))
            reject_mutations(lib, flags, deferred, "refinement",
                             (("active && t[0].2", "t[0].2"),), expected="assertion failed")
            reject_mutations(lib, flags, sealed_reader, "sidecar_retry_cost",
                             (("cost:s.cost+7,..s", "cost:s.cost+8,..s"),))
            reject_mutations(lib, flags, sealed_reader, "sidecar_terminal",
                             (("exit:Some(74),cost:s.cost+12", "exit:Some(status),cost:s.cost+12"),))
            reject_mutations(lib, flags, sealed_reader, "enrolled_delivery",
                             (("equal_capacity(tokens(response),wire::DELIVERY_CAPACITY as nat,1024)",
                               "equal_capacity(tokens(response),255,1024)"),), expected="precondition not satisfied")
            reject_mutations(lib, flags, sealed_reader, "client_text",
                             (("match reply.disposition { wire::ReplyDisposition::Answer => Some(reply.len), _ => None }", "None"),))
            reject_mutations(lib, flags, publication, "client_request",
                             (("    Ok(body)\n", "    body[0]=0;\n    Ok(body)\n"),))
            reject_mutations(lib, flags, publication, "pending_private_cut",
                             (("if returned_positive(v) && progress", "if progress"),))
            reject_mutations(lib, flags, publication, "dispatcher_text_cut",
                             (("|| l.is_some()!=r.is_some()", ""),))
            reject_mutations(lib, flags, publication, "generated_port_cut",
                             (("let payload_diff=stop_left!=stop_right", "let payload_diff=false"),))
            reject_mutations(lib, flags, publication, "reference_user",
                             (("    Some((record,stopped))", "    None"),))
            reject_mutations(lib, flags, publication, "ordinary_generation",
                             (("Err(_)=>numerical_record(Ghost(weights),Ghost(request)),",
                               "Err(_)=>[0u8;wire::RESPONSE_BYTES],"),))
            reject_mutations(lib, flags, publication, "ordinary_record",
                             (("first:ids[0],second:ids[1]", "first:ids[0],second:ids[0]"),),
                             expected="postcondition not satisfied")
            reject_mutations(lib, flags, publication, "common_publication",
                             (("owner:k,record:bytes", "owner:k,record:response"),
                              ("if enabled && published &&", "if enabled &&")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path)
    parser.add_argument("--transport-boundary",action="store_true")
    parser.add_argument("--canonical-client", action="store_true",
                        help="include the in-place sender using the canonical inference export")
    parser.add_argument("--shared-record", action="store_true", help="use the deployed canonical record preparation export")
    parser.add_argument("--uniform-unpack-source", type=Path, help="staged source for the candidate response helpers")
    parser.add_argument("--uniform-exchange", action="store_true", help="verify the dummy exchange on semantic refusal")
    parser.add_argument("--uniform-decode", action="store_true", help="verify the post-cutoff private decoder and output gate")
    parser.add_argument("--allocation-free-withheld", action="store_true",
                        help="bind the output proof to the client with the zero-sized NoCheckpoint error")
    parser.add_argument("--common-refusal", action="store_true", help="bind the single post-decode refusal gate")
    parser.add_argument("--relay-packet", action="store_true", help="join the nested Noise reductions to the physical retirement game")
    args=parser.parse_args()
    check(args.exports,args.transport_boundary,args.canonical_client,args.shared_record,args.uniform_unpack_source,args.uniform_exchange,args.uniform_decode,args.allocation_free_withheld,args.common_refusal,args.relay_packet)
