"""Install the existing bounded chat-template capacity proof in the opt-in tokenizer."""
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent

# Only these definitions from the application proof are needed for the
# bound. Their specs and proof bodies remain shared with that proof.
DEFINITIONS = (
    'decomposition_index','insertion_index','scalar_width','scalars','weight','push_weight',
    'allowance','row_parts','good_row','decomposition_rows','check_row','check_decompositions',
    'scalar_expansion','concat_weight','ordered_width','budget','decompose_fits','join_budget',
    'input_budget','ascii','ascii_budget','check_ascii','ascii_template','check_ascii_template',
    'bounded_ordering',
)
CHECKS = {'scalar_width','check_row','check_decompositions','check_ascii','check_ascii_template'}


def definitions(names, const_checks):
    admission = (HERE/'prompt_admission.rs').read_text()
    definitions = []
    for name in names:
        pattern = rf'^(?:pub )?(?:(?:open spec|proof) )?fn {name}\(.*?^\}}'
        matched = re.findall(pattern, admission, flags=re.MULTILINE | re.DOTALL)
        if len(matched) != 1:
            raise ValueError(f'expected exactly one application capacity definition for {name}')
        definition, = matched
        if name in const_checks:
            definition = definition.replace(f'fn {name}(', f'const fn {name}(', 1)
        definitions.append(definition)
    return 'verus! {\n' + '\n\n'.join(definitions) + '\n}\n'


def install(src):
    (src/'capacity_admission.rs').write_text(definitions(DEFINITIONS, CHECKS))
    shutil.copyfile(HERE/'canonical_capacity.rs', src/'canonical_capacity.rs')
    with (src/'tokenizer_normalization.rs').open('a') as out:
        out.write('\n#[path = "canonical_capacity.rs"] pub mod capacity;\n')
