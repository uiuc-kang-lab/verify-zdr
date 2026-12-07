"""Run the selected mathematical articles in a fresh stock HOL Light bytecode process."""
import json
from pathlib import Path
import shutil
import subprocess


def replay(native, tools, work, fetch, timeout, files, sources, theorems):
    paths, before = native.source_inventory(tools, fetch)
    hol, s2n = paths['hol_light'], paths['s2n_bignum']
    env = native.environment(hol)
    commands = {}
    for name in ('make', 'ocaml', 'ocamlc', 'ocamlrun', 'ocamlmktop', 'ocamlfind', 'camlp5', 'camlp5r'):
        found = shutil.which(name)
        if found is None:
            raise ValueError(f'missing command {name}')
        commands[name] = dict(command=name, invocation_path=found, path=str(Path(found).resolve()),
                              sha256=native.sha(found))
    env['OCAMLFIND_COMMANDS'] = ' '.join(k + '=' + commands[k]['path'] for k in ('ocamlc', 'ocamlmktop'))

    def run(name, directory, args):
        native.reuse.run([str(arg) for arg in args], directory, env, work / (name + '.log'), timeout)

    def query(*args):
        return subprocess.check_output(args, env=env, cwd=work, text=True, timeout=timeout).strip()

    driver = work / 'input.ml'
    driver.write_text(''.join(f'loadt {json.dumps(str(p))};;\n' for p in sources)
                      + 'List.iter (fun th -> if frees(concl th) <> [] then failwith "free theorem variable") ['
                      + '; '.join(theorems) + '];;\n' + native.proof_footer(theorems))
    files[str(driver)] = native.sha(driver)
    files[str(Path(__file__))] = native.sha(Path(__file__))

    zarith = Path(query('ocamlfind', 'query', 'zarith'))
    unix = Path(query('ocamlfind', 'query', 'unix'))
    stdlib = Path(query('ocamlc', '-where'))
    suffix = query('ocamlc', '-config-var', 'ext_dll')
    # Package installations can put the shared stubs beside the .cma or in
    # their parent's stublibs directory. Record the paths passed to the linker.
    stub_dir = work / 'stublibs'
    stub_dir.mkdir()
    external = [zarith / 'zarith.cma', unix / 'unix.cma']
    for library, package in [('dllzarith', zarith), ('dllunix', unix)]:
        choices = (package / 'stublibs', package.parent / 'stublibs', stdlib / 'stublibs', package)
        stub = next((folder / (library + suffix) for folder in choices if (folder / (library + suffix)).is_file()), None)
        if stub is None:
            raise ValueError(f'cannot locate the OCaml shared stub {library}{suffix}')
        staged = stub_dir / stub.name
        shutil.copyfile(stub, staged)
        external.extend([stub, staged])
    for p in external:
        files[str(p)] = native.sha(p)

    run('hol-clean', hol, ['make', 'clean'])
    run('hol-build', hol, ['make', 'HOLLIGHT_USE_MODULE=1', 'hol.sh', 'hol_lib.cmo'])
    objects = [hol / name for name in ('bignum.cmo', 'hol_loader.cmo', 'hol_lib.cmo')]
    for p in [*objects, hol / 'pa_j.cmo', hol / 'hol.sh']:
        files[str(p)] = native.sha(p)
    # Keep the generated .cma in the run directory. The pinned upstream tree
    # has an independently checked inventory of permitted build products.
    archive = work / 'hol_lib.cma'
    run('byte-library', work, ['ocamlfind', 'ocamlc', '-package', 'zarith', '-linkpkg', '-a', '-o', archive, *objects])
    expanded, compiled, executable = (work / n for n in ('proof.ml', 'proof.cmo', 'proof.byte'))
    run('inline', s2n, ['ocaml', hol / 'inline_load.ml', driver, expanded])
    run('compile', s2n, [hol / 'hol.sh', 'compile-byte', expanded, '-o', compiled, '-w', '-a'])
    run('link', work, [hol / 'hol.sh', 'link-byte', '-I', stub_dir, '-dllpath', stub_dir, compiled, '-o', executable])
    for p in (archive, expanded, compiled, executable):
        files[str(p)] = native.sha(p)
    run('kernel', s2n, [commands['ocamlrun']['path'], executable])
    statements = native.validate_log((work / 'kernel.log').read_text(), theorems)
    _, after = native.source_inventory(tools)
    native.check_tools(commands)
    for name in before:
        for key in ('archive_sha256', 'source_sha256', 'allowed_generated_files'):
            if before[name][key] != after[name][key]:
                raise RuntimeError(f'pinned {name} inputs changed during replay')
    native.check_unchanged({}, {}, files)
    return dict(passed=True, execution_backend='fresh stock OCaml bytecode', theorems=statements,
                upstream=before, tools=commands, verified_files=files,
                logs={p.name: native.sha(p) for p in work.glob('*.log')}, whole_application=False)
