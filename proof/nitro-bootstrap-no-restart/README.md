# The pinned Nitro PID 1 forks once and requests a restart

In the selected public ARM64 init, the ordinary parent can call libc fork at most once. It waits for the child identified by that fork. Once wait reports that child, every returning status arm reaches Linux `reboot(LINUX_REBOOT_CMD_RESTART)`. If the reboot call returns, C main returns zero. A fresh boot, whether requested by Linux or by the enclave supervisor, is a separate execution. This article establishes control flow in the identified init file. It leaves the kernel’s response, the lifetime of the enclave, and physical disposal open.

The 738,616-byte static ELF has SHA-256 `c478b57a645ec594df9c355824f571bb684ca559d35ab380bb0cda81a0dc590d`, Git blob `4825177283ee249df32fc07e129805380fe62a64`, and GNU build ID `5207a47405337803a28f26249471425c3618157e`. The original and framed service hashes are taken from the existing native service lifecycle receipt. Applying the result to a selected deployment additionally requires a successful binding of the measured bootstrap, customer root and command to those inputs. [Pinned public init](https://github.com/aws/aws-nitro-enclaves-cli/blob/536dca352e130e23bb39b6227753c91ad702048d/blobs/aarch64/init) · [Native service lifecycle receipt](../machine/lifecycle/receipt.json)

## Ordinary paths

| Where | What the selected instructions do |
| --- | --- |
| Entry `0x410980` | The linked startup passes its main trampoline to libc, then enters C main at `0x4102a0`. Normal return goes to libc exit. |
| Parse `0x410438..0x410464` | The program opens `/env` and `/cmd` and retains the parsed vectors in X26 and X25. Given a readable, single-line `/service\n` command and successful allocation, the linked line parser produces `["/service", NULL]`. The checker covers both observed EOF indications after the line, and the parser’s allocation-failure exit. |
| Root setup and fork `0x4106d4` | Main closes the file streams, removes the two configuration files, switches to the customer root and reaches one libc fork site on successful initialization. All 145 main nodes on any returning route from the completed parse to fork preserve both vector registers. For the ordinary ABI, the libc fork wrapper has three alternative calls to the same clone helper. No continuation through the wrapper can make another such call. The clone has flags `0x01200011`, which include SIGCHLD. |
| Child `0x41073c..0x4107b4` | With a nonempty command the child passes its first string, its argument vector and the selected environment to execvpe. The slash-containing `/service` path reaches Linux execve directly. A successful kernel exec replaces the child. If execvpe returns, the child reaches its fatal exit helper. A failed putenv also exits. |
| Alternative child commands | An empty command stream yields a null vector and selects the static `["sh", NULL]` plus a PATH search. A null environment selects the linked default PATH vector. On the direct service attempt, ENOEXEC reaches a second execve call for `/bin/sh` with `["/bin/sh", "/service", NULL]` and the same environment. ENOENT takes the ordinary error return. The bare-name example stops at PATH-search entry; resolution and successful availability of a shell depend on the child filesystem. |
| Parent wait `0x4106e8..0x4106f8` | Both linked libc routes invoke Linux wait4 with PID −1, the local status address, flags 0 and null rusage. An unrelated nonnegative result causes another wait. Any negative libc return takes the fatal path. In particular, both returning paths for kernel −EINTR set errno to EINTR and reach that path. Failure of fork also exits. |
| Matched child `0x4106fc..0x410718` | A nonzero low seven status bits chooses the signal diagnostic, otherwise a nonzero exit byte chooses the exit diagnostic. Otherwise no diagnostic is printed. All three arms, when their calls return normally, request Linux restart with command `0x01234567` (19,088,743). |
| Returned reboot `0x41071c..0x410738` | The return register from reboot is ignored. Main restores its saved return address and returns zero. Its remaining graph has eight instructions, with no edge to fork or exec. |

A running or parked service can leave PID 1 blocked indefinitely. An indefinite sequence of unrelated children may also prevent the wait from matching. The selected service’s own fork/kill/poweroff/park logic belongs to the predecessor receipt. PID 1 requests restart only on the matched-return path described here. A returning logging helper may affect errno on a fatal arm, so this article states the exit edge, without assigning it a fixed exit code.

## Method and assumptions

`image.py` verifies the ELF identity, reads file-backed loads and decodes all 427 words of C main using Capstone. Its 443-edge graph follows both sides of each conditional branch and includes no unclassified indirect control instruction. Direct helper calls can return normally to the next word or never return. The two identified fatal helpers enter libc exit. The checker also decodes the whole fork wrapper and both paths through wait4.

`supervision.rs` proves that its executable graph checker accepts exactly its declared certificate predicate. For every finite walk, `retained` propagates the checked phase and `one_fork` proves that a fork at one position excludes a fork at every later position. The original decoded graph instantiates the theorem by running the erased, verified checker. The startup, fork/wait ABI, Linux command and child-launch cuts combine decoder assertions, 50 Triton expression checks and concrete interpretation of the stored instructions. A symbolic expression is accepted only if its negation is unsatisfiable and its expected equality is satisfiable. The ELF remains data throughout replay.

The model assumes ordinary AArch64 instruction semantics, valid stack/TLS/storage and pointer authentication, ordinary ABI-preserving helpers, and no unexpected reentry through async handlers, atfork or exit callbacks. Stdio, the allocator and selected libc string and cancellation helpers have their ordinary modeled contracts. Setup, root mounts and read/execute permissions must succeed for the service launch path. Linux must implement the stated process/syscall interface and select the identified init as PID 1 for the system-level interpretation. Launch of the intended service further requires the expected configuration, root file contents and successful exec. The host checker does not boot an enclave or invoke any ARM64 syscall. Timing, kernel liveness, physical erasure, and restart behavior outside this process remain external.

## Replay

Use Python 3.12 with the Linux x86_64 `capstone==5.0.6` and `triton-library==1.0.0rc4` packages, and the repository’s selected Verus distribution. Supply the pinned upstream file as data. From the repository root run

```sh
source scripts/env.sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/nitro-bootstrap-no-restart/check.py \
    /path/to/pinned/aarch64/init --verus "$ZDR_VERUS" --check
```

For a sparse checkout, add `--sources /path/to/full/checkout` for the lifecycle receipt. The checker builds in a fresh temporary directory. Use a writable, executable scratch filesystem for `TMPDIR`. Seven in-memory instruction counterfactuals change the wait, launch or restart result. Two strict Verus counterfactuals drop phase propagation or the walk premise. Each must fail its associated check. Both selected service profiles also reject an opposite image, different init, altered restart command, extra fork budget and claimed physical disposal. The receipt records source/tool hashes, graph digest, cut addresses, symbolic equalities and the concrete launch traces.
