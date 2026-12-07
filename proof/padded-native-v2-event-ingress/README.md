# Trusted ingress for the native V2 notice pipes

The ingress opens two distinct anonymous pipes for an enrolled address. Pass the two writer descriptors to the existing native collector and close the launcher's local copies after spawning it. The ingress owns the nonblocking reader descriptors. A trusted launcher with existing readers can bind their descriptors through `NoticeIngress`, which retains its own copies. The counterpart writer, enrolled address and reader custody come from that launch. [Ingress](ingress.py) · [Native collector](../padded-native-v2-live-events/collector.py)

`open_session(address)` returns the ingress, prompt writer and completion writer in that order. The trusted caller routes `poll_prompt()` to the admitted public interface and keeps `poll_completion()` inside the client. Each method yields the existing typed notice or no notice. Completion waits for an accepted prompt consumed by that ingress, including when the two pipes are polled in reverse order. A local marker leaves service confirmation and recipient delivery to their existing rules. [Notice types](../padded-native-v2-event-source/event_source.py)

Each pipe accepts the collector's exact newline-delimited publication shape and the enrolled address. The parser retains bounded partial bytes across would-block returns. An empty EOF supplies no event. A truncated EOF, duplicate notice, crossed channel or address, or malformed record raises a local protocol error and retires that reader. A previously accepted notice retains its value. `stop()` retires both readers and any unfinished records. Caller-side protocol errors stay inside the trusted boundary.

The replay uses the real collector publication function with anonymous pipes, including inherited writer descriptors in a separate Linux process. It covers one-byte reads, coalesced duplicates, partial records, EOF, stop, and the rejected records and descriptors. Run on Linux with Python 3.11 or later.

```sh
python3.11 -B proof/padded-native-v2-event-ingress/check.py
```

Applying this ingress to deployment still needs a live x86 witness for the native collector, actual registration and custody for the two channels, and a trace law for publication, read delay and reader failures. [Checks and replay receipt](evidence.json)
