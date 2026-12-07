#!/usr/bin/env bash
# Workspace-local ARM64 Linux validation VM. Host installs and VM boot are separate.
set -euo pipefail
root="$(cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$root"
[[ "$(uname -s):$(uname -m)" == Darwin:arm64 ]] || { echo 'Requires an Apple Silicon Mac.' >&2; exit 1; }
export LIMA_HOME="$root/.tools/lima-state"
lima="$root/.tools/lima-dist-2.3.0/bin/limactl"
python="$root/.tools/reference/bin/python"
config="$root/target/linux-vm.yaml"
exports="$root/target/linux-vm-export"

guard_disk() {
    "$python" - "$1" <<'PY'
import shutil, sys
free = shutil.disk_usage('.').free
minimum = int(sys.argv[1]) * 1024**3
if free < minimum:
    raise SystemExit(f'Host disk guard: {free / 1024**3:.1f} GiB free; need {minimum / 1024**3:.0f} GiB.')
print(f'Host disk free: {free / 1024**3:.1f} GiB')
PY
}

download() {
    local url="$1" destination="$2" digest="$3"
    if [[ ! -f "$destination" ]]; then
        curl --fail --location --proto '=https' --tlsv1.2 --retry 3 --output "$destination.download" "$url"
        mv "$destination.download" "$destination"
    fi
    "$python" - "$destination" "$digest" <<'PY'
import hashlib, pathlib, sys
path = pathlib.Path(sys.argv[1])
with path.open('rb') as file:
    digest = hashlib.file_digest(file, 'sha256').hexdigest()
if digest != sys.argv[2]:
    raise SystemExit('SHA-256 mismatch: ' + str(path))
print('Verified', path.name, digest)
PY
}

case "${1:-status}" in
prepare)
    if [[ -f .tools/lima-2.3.0-Darwin-arm64.tar.gz && -f .tools/lima-images/ubuntu-24.04-server-cloudimg-arm64.img ]]; then
        guard_disk 4
    else
        guard_disk 20
    fi
    mkdir -p .tools/lima-dist-2.3.0 .tools/lima-images "$exports"
    download https://github.com/lima-vm/lima/releases/download/v2.3.0/lima-2.3.0-Darwin-arm64.tar.gz \
        .tools/lima-2.3.0-Darwin-arm64.tar.gz b7af444bd8f91d3c307477e562f2cf3bd7595d62b9429185e4fa841563578cfc
    "$python" - <<'PY'
import tarfile
with tarfile.open('.tools/lima-2.3.0-Darwin-arm64.tar.gz') as archive:
    archive.extractall('.tools/lima-dist-2.3.0', filter='data')
PY
    download https://cloud-images.ubuntu.com/releases/noble/release-20261017/ubuntu-24.04-server-cloudimg-arm64.img \
        .tools/lima-images/ubuntu-24.04-server-cloudimg-arm64.img 50e24e1fb79e89116e939d90aa7738f7af48c442fa1bc2510131e0b39c50348e
    "$python" - <<'PY'
import json, pathlib
root = pathlib.Path.cwd()
source = root / 'target/linux-vm-share/source'
source.mkdir(parents=True, exist_ok=True)
config = {
    'vmType': 'vz', 'arch': 'aarch64', 'cpus': 2, 'memory': '6GiB', 'disk': '16GiB',
    'images': [{'location': str(root/'.tools/lima-images/ubuntu-24.04-server-cloudimg-arm64.img'),
                'arch': 'aarch64', 'digest': 'sha256:50e24e1fb79e89116e939d90aa7738f7af48c442fa1bc2510131e0b39c50348e'}],
    'mountType': 'virtiofs', 'mounts': [
        {'location': str(source), 'mountPoint': '/mnt/zdr-source', 'writable': False},
        {'location': str(root/'.tools/qwen3'), 'mountPoint': '/mnt/qwen-assets', 'writable': False},
        {'location': str(root/'target/linux-vm-export'), 'mountPoint': '/mnt/zdr-export', 'writable': True},
    ],
    'containerd': {'system': False, 'user': False},
    'ssh': {'loadDotSSHPubKeys': False, 'forwardAgent': False, 'forwardX11': False},
    'networks': [], 'networkOpts': {'hostLoopback': False}, 'propagateProxyEnv': False,
    'portForwards': [{'guestIP': '0.0.0.0', 'proto': 'any', 'ignore': True}],
}
(root/'target/linux-vm.yaml').write_text(json.dumps(config, indent=2)+'\n')
PY
    "$lima" validate "$config"
    echo 'Prepared pinned runtime, image and read-only source/model mounts; no VM has been booted.'
    ;;
stage)
    if [[ -f "$LIMA_HOME/qwen-linux/ha.pid" ]]; then
        echo 'Stop the guest before staging a different source snapshot.' >&2; exit 1
    fi
    revision="${2:?Pass the exact committed source revision}"
    [[ "$revision" =~ ^[0-9a-f]{40}$ ]] || { echo 'Expected a full commit hash.' >&2; exit 1; }
    mkdir -p "$exports"
    git archive --format=tar --output "$exports/source.tar" "$revision"
    "$python" - "$revision" <<'PY'
import hashlib, json, pathlib, shutil, sys, tarfile
root=pathlib.Path.cwd()
source=root/'target/linux-vm-share/source'
if source.exists(): shutil.rmtree(source)
source.mkdir(parents=True)
archive=root/'target/linux-vm-export/source.tar'
with tarfile.open(archive) as file: file.extractall(source, filter='data')
with archive.open('rb') as file: digest=hashlib.file_digest(file,'sha256').hexdigest()
files = {str(path.relative_to(source)): hashlib.sha256(path.read_bytes()).hexdigest()
         for path in sorted(source.rglob('*')) if path.is_file()}
record={'source_commit':sys.argv[1], 'source_archive_sha256':digest, 'files_sha256': files}
(root/'target/linux-vm-export/source.json').write_text(json.dumps(record,indent=2)+'\n')
print('Staged exact committed source:',sys.argv[1])
PY
    ;;
start)
    if [[ -f "$LIMA_HOME/qwen-linux/lima.yaml" ]]; then guard_disk 8; else guard_disk 18; fi
    [[ -f "$exports/source.json" ]] || { echo 'Stage an exact source commit before starting.' >&2; exit 1; }
    if [[ -f "$LIMA_HOME/qwen-linux/lima.yaml" ]]; then
        "$lima" start --tty=false qwen-linux
    else
        "$lima" start --name=qwen-linux --tty=false "$config"
    fi
    "$lima" shell qwen-linux uname -a
    ;;
test)
    disk_monitor=''
    cleanup() {
        if [[ -n "$disk_monitor" ]]; then
            kill "$disk_monitor" 2>/dev/null || true
            wait "$disk_monitor" 2>/dev/null || true
        fi
        "$lima" stop --tty=false qwen-linux || true
    }
    trap cleanup EXIT
    trap 'exit 129' HUP
    trap 'exit 130' INT
    trap 'exit 143' TERM
    rm -f "$exports/reports/success.json" "$exports/vm-receipt.json"
    guard_disk 8
    "$python" - "$0" <<'PYIDENTITY'
import hashlib, json, pathlib, sys
root=pathlib.Path.cwd()
exports=root/'target/linux-vm-export'
record=json.loads((exports/'source.json').read_text())
def digest(path):
    with path.open('rb') as file: return hashlib.file_digest(file, 'sha256').hexdigest()
assert digest(exports/'source.tar') == record['source_archive_sha256'], 'Source archive changed'
source=root/'target/linux-vm-share/source'
actual={str(p.relative_to(source)):digest(p) for p in source.rglob('*') if p.is_file()}
assert actual == record['files_sha256'], 'Staged source changed'
receipt={key:record[key] for key in ('source_commit','source_archive_sha256')}
receipt.update({'helper_sha256':digest(pathlib.Path(sys.argv[1])),
    'vm_config_sha256':digest(root/'target/linux-vm.yaml'),
    'actual_vm_config_sha256':digest(root/'.tools/lima-state/qwen-linux/lima.yaml'),
    'lima_archive_sha256':digest(root/'.tools/lima-2.3.0-Darwin-arm64.tar.gz'),
    'ubuntu_image_sha256':digest(root/'.tools/lima-images/ubuntu-24.04-server-cloudimg-arm64.img'),
    'vm_driver':'Apple Virtualization.framework', 'cpus':2, 'memory_gib':6, 'disk_gib':16,
    'public_fixture_swap_gib':2, 'scope':'Native ARM64 Linux guest; not a TEE run.'})
(exports/'vm-inputs.json').write_text(json.dumps(receipt,indent=2)+'\n')
PYIDENTITY
    (
        while true; do
            sleep 15
            if ! guard_disk 4 > "$exports/disk-guard.log" 2>&1; then
                echo 'Host disk reserve below 4 GiB; stopping only the validation VM.' >> "$exports/disk-guard.log"
                "$lima" stop --tty=false --force qwen-linux || true
                exit 1
            fi
        done
    ) &
    disk_monitor=$!
    "$lima" shell qwen-linux bash -s <<'GUEST'
set -euo pipefail
[[ "$(uname -m)" == aarch64 ]]
export DEBIAN_FRONTEND=noninteractive
sudo apt-get update
sudo apt-get install -y --no-install-recommends build-essential curl ca-certificates unzip \
    python3.12-venv git binutils rsync
sudo apt-get clean
# Swap contains only public fixtures in this development VM, not private requests.
if [[ ! -e /zdr-public-fixtures.swap ]]; then
    sudo fallocate -l 2G /zdr-public-fixtures.swap
    sudo chmod 600 /zdr-public-fixtures.swap
    sudo mkswap /zdr-public-fixtures.swap
fi
if ! swapon --show=NAME --noheadings | grep -Fxq /zdr-public-fixtures.swap; then
    sudo swapon /zdr-public-fixtures.swap
fi
guest="$HOME/zdr-linux"
mkdir -p "$guest"
rsync -a --delete --exclude=.tools --exclude=target /mnt/zdr-source/ "$guest/"
cd "$guest"
python3 - <<'PYSOURCE'
import hashlib, json, pathlib
record=json.loads(pathlib.Path('/mnt/zdr-export/source.json').read_text())
for name, expected in record['files_sha256'].items():
    assert hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() == expected, name
PYSOURCE
mkdir -p .tools/qwen3
ln -sfn /mnt/qwen-assets/weights.f32 .tools/qwen3/weights.f32
python3 - <<'PY'
import json, pathlib
revision = json.loads(pathlib.Path('models/qwen3-0.6b.json').read_text())['revision']
path = pathlib.Path('/mnt/qwen-assets/hf/models--Qwen--Qwen3-0.6B/snapshots') / revision
assert path.is_dir(), path
pathlib.Path('.tools/qwen3/snapshot.txt').write_text(str(path)+'\n')
PY
./scripts/bootstrap.sh
python3.12 -m venv .tools/reference
.tools/reference/bin/python -m pip install --no-cache-dir -r scripts/reference-requirements.txt
PYTHONPATH=scripts .tools/reference/bin/python - <<'PY'
from qwen_provenance import verify_assets
assets = verify_assets()
print('Verified guest model assets:', assets['revision'], assets['weights_sha256'], flush=True)
PY
python3 - <<'PYMETA'
import json, os, pathlib, platform
pathlib.Path('/mnt/zdr-export/guest-platform.json').write_text(json.dumps({
    'platform': platform.platform(), 'machine': platform.machine(),
    'page_bytes': os.sysconf('SC_PAGE_SIZE'), 'vm_driver': 'Apple Virtualization.framework',
    'cpus': os.cpu_count(), 'configured_memory_gib': 6,
    'scope': 'Native ARM64 Linux guest; not a TEE run.'
}, indent=2)+'\n')
PYMETA
uname -a > /mnt/zdr-export/uname.txt
free -h > /mnt/zdr-export/memory.txt
df -h . > /mnt/zdr-export/disk.txt
./scripts/check-linux.sh 2>&1 | tee /mnt/zdr-export/check-linux.log
mkdir -p /mnt/zdr-export/reports /mnt/zdr-export/proof-regressions
rsync -a --delete target/linux-validation/aarch64/ /mnt/zdr-export/reports/
rsync -a --delete target/proof-regressions/ /mnt/zdr-export/proof-regressions/
cp target/embedded/qwen-embedded /mnt/zdr-export/qwen-embedded-aarch64
free -h > /mnt/zdr-export/memory-final.txt
df -h . > /mnt/zdr-export/disk-final.txt
python3 - <<'PYRECEIPT'
import hashlib, json, pathlib
exports=pathlib.Path('/mnt/zdr-export')
record=json.loads((exports/'source.json').read_text())
# The existing embedded checker deliberately writes this generated report.
expected_output='validation/embedded-reference.json'
for name, expected in record['files_sha256'].items():
    if name != expected_output:
        assert hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() == expected, name
receipt=json.loads((exports/'vm-inputs.json').read_text())
receipt['expected_generated_report']={
    'path':expected_output,
    'sha256':hashlib.sha256(pathlib.Path(expected_output).read_bytes()).hexdigest()}

receipt['guest']=json.loads((exports/'guest-platform.json').read_text())
receipt['validation']=json.loads((exports/'reports/success.json').read_text())
with (exports/'qwen-embedded-aarch64').open('rb') as file:
    receipt['executable_sha256']=hashlib.file_digest(file,'sha256').hexdigest()
receipt['passed']=True
(exports/'vm-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
PYRECEIPT
GUEST
    ;;
stop) "$lima" stop --tty=false qwen-linux ;;
status) "$lima" list --json ;;
*) echo 'Usage: scripts/check-local-linux.sh prepare|stage COMMIT|start|test|stop|status' >&2; exit 1 ;;
esac
