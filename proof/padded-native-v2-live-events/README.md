# Live collector for the selected V2 client

The collector runs the original pinned, sealed client as its own Linux x86-64 child after the existing operator signature and policy checks pass. It owns the child's first ptrace stop, verifies the original exec and matches the executable mapping to the sealed file identity. At the selected handshake-success edge `0x1cb6d4 → 0x1cb704`, it reads the stream descriptor from the original client slot at `rsp + 4`, checks the connected IPv4 relay endpoint and records the socket inode. Later events require that same descriptor identity, executable mapping and child lifetime. A child exec or task creation after enrollment ends collection. [Collector](collector.py) · [Profile launcher](../../tee/release/run_padded_v2.py)

The controller first arms the approval address, then the four prompt destinations, and then the local receipt destination only on prompt acceptance. It uses hardware execution breakpoints and preserves the executable text. It checks the kernel signal cause, reported address, native instruction pointer, enabled debug slots and the one matching DR6 slot at every event. Other signal-delivery stops are forwarded with their original signal and produce no notice. [Linux interface](linux.py) · [Kernel ptrace breakpoint and debug-register handling](https://github.com/torvalds/linux/blob/v6.6/arch/x86/kernel/ptrace.c#L439-L641) · [x86-64 ptrace register layout](https://github.com/torvalds/linux/blob/v6.6/arch/x86/include/asm/user_64.h#L63-L123)

The trusted caller supplies the enrolled address and two distinct inherited blocking anonymous pipe write ends. The collector writes the address and acceptance bit to the prompt pipe and sends an address-only completion marker to the trusted internal pipe. The child inherits neither pipe. The caller must retain custody of the internal reader, route prompt notices to the admitted interface, and bind the address to its original session registration. Service confirmation and private stdout delivery continue through their existing checks. [Notice projection](../padded-native-v2-event-source/README.md)

```sh
python3 -B proof/padded-native-v2-live-events/collector.py \
  CLIENT POLICY.json OPERATOR_KEY NUMERIC_IPV4:PORT TOKENS ADDRESS \
  --prompt-fd PROMPT_WRITER --completion-fd TRUSTED_WRITER
```

The selected collector requires native Linux x86-64 with 4 KiB pages, ptrace and pidfd support, usable hardware execution breakpoints and a numeric IPv4 relay. The controller stops execution while it validates each event, installs new breakpoints and publishes the notice. Pipe backpressure can hold that stop. The deployment trace laws must include these delays, new scheduling cuts and attribution or publication failures.

## Local checks

Run `python3 -B proof/padded-native-v2-live-events/check.py` with Capstone. It checks the selected x86 descriptor and approval edge, debug-register recognition and controls, and live local Linux handling of a sealed fixture child, a userspace SIGTRAP, file descriptor inheritance, loopback stream identity and the separate outputs. The recorded rehearsal used the Linux ARM64 proof host. Deployed x86 execution of the collector and its delivery through the original session interface still require a hardware witness. [Checker](check.py) · [Replay receipt](evidence.json)
