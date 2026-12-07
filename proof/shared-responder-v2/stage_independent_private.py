"""Check the independently retained original account and actual private-only returned cuts."""
from pathlib import Path
import shutil
HERE=Path(__file__).resolve().parent
CRATE='independent_private'
ARTICLE=HERE/'independent_private.rs'
ROUNDS=HERE/'independent_private_rounds.rs'
INPUTS=(Path(__file__),ARTICLE,ROUNDS)
# Verus needs the transitive public application types, including the exported scheduler state.
DEPS=('tokenizer_std_specs','confined_inference','confined_boundary','confined_producer','query_driver','wire_origin','issued_inputs',
      'application_frame','issued_outputs','external_continuation','public_external','run_custody','approved_first','client_stream_io','client_stream',
      'ideal_port_boundary','application_scheduler','joint_environment','joint_port_delivery','owned_application')
BODIES=12
ADDED_BODIES=BODIES

def attach(work,entries):
    dst=work/CRATE
    dst.mkdir()
    for f in (ARTICLE,ROUNDS):shutil.copyfile(f,dst/f.name)
    if CRATE in entries:raise ValueError('independent original application is already staged')
    entries[CRATE]=(dst/ARTICLE.name,DEPS)
    return entries[CRATE]

CONTROLS=(
    ('misaddress_the_original_admission',ARTICLE.name,None,'Original::connect','l.connect(reg,pool,a,c,handler,id,request,response)','l.connect(reg,pool,a,a,handler,id,request,response)'),
    ('replace_the_independent_original_body',ARTICLE.name,None,'Original::submit','a.submit(l,v.as_slice())','a.submit(l,&[])'),
    ('return_no_original_record_after_delivery',ARTICLE.name,None,'Original::poll','(response,Ghost(LegacyStep','(None,Ghost(LegacyStep'),
    ('withhold_an_original_activation_until_v2_runs',ROUNDS.name,'rounds','ReturnedCuts::activate','if do_old{origin.poll(ledger)}','if do_v2 && do_old{origin.poll(ledger)}'),
    ('miss_a_different_destination_with_equal_records',ROUNDS.name,'rounds','Turn::discrepancy','self.v2().unwrap().address!=self.recipient().unwrap().address() || self.v2().unwrap().bytes!=','self.v2().unwrap().bytes!='),
)
