# Hardware instruction-counter support in the enrolled guest kernel

The Qwen service, protected origin v2 and signed counter diagnostic EIFs contain the same kernel section, SHA-256 `7b33369dda8028f523f76563f50afe7344fb483b079d7abde997537c807321bd`. The stripped Linux ELF extracted from it implements native x86-64 syscall 298, `perf_event_open`. Following the ordinary dispatcher with that syscall number reaches `__x64_sys_perf_event_open` at `0xffffffff81208130`, which calls `__do_sys_perf_event_open` at `0xffffffff81204b10`. The implementation contains calls into `perf_event_alloc` and then `perf_init_event`. The kernel's separate unimplemented-syscall stub at `0xffffffff81003a80` returns `-ENOSYS`. A control that redirects the selected dispatcher leaf to that stub fails replay. [Binary check](check_guest_perf_dispatch.py)

The compiled Intel driver maps hardware event index 1, retired instructions, to architectural event selector `0xc0`. Its architectural initialization path reads CPUID leaf 0x0A and returns `-ENODEV` when the event-mask length in EAX[31:24] is at most six. The signed diagnostic reported CPUID.0A:EAX equal to zero and `ENOENT` at event creation for both task and CPU modes. Consequently those two requests produced no instruction counts. Which PMU initialization or lookup branch actually ran lies outside the static check. [Signed diagnostic](guest-counter-fixture/replay.json)

Replay verifies the full hashes of all supplied EIFs against their enrolled records before comparing kernel sections. The check uses local files, GNU objdump and Python.

```sh
python3 proof/v3-oblivious-inference/check_guest_perf_dispatch.py \
  "$QWEN_SERVICE_EIF" "$RECIPIENT_V2_EIF" --diagnostic "$COUNTER_EIF"
```
