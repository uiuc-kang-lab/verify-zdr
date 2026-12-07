"""Select a public retirement age in an independently supervised V3 stage."""
from pathlib import Path


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError("unexpected lifecycle stage at " + old.splitlines()[0])
    return source.replace(old, new)


def install(root: Path, seconds: int):
    if type(seconds) is not int or not 1 <= seconds <= 2**32 - 1:
        raise ValueError("public lifetime must be a positive u32 number of seconds")
    if not (root/"tee/nitro/src/protocol/supervised_model.rs").is_file():
        raise ValueError("public lifetime requires the independently supervised service")
    controller = root/"tee/boundary/src/lifecycle.rs"
    adapter = root/"tee/nitro/src/bin/service.rs"
    code = controller.read_text()
    marker = "    /// A-WAIT:"
    code = replace_once(code, marker, """    /// A public retirement policy may return true after its public timer.
    /// It preserves the exact unreaped child and all confinement state.
    fn await_public_retirement(&mut self) -> (retire: bool)
        requires old(self).snapshot().role == Role::Supervisor, old(self).snapshot().child is Some,
        ensures final(self).snapshot() == old(self).snapshot(),
    { false }

""" + marker)
    marker = "        Fork::Supervisor(pid) => {\n            loop"
    code = replace_once(code, marker, """        Fork::Supervisor(pid) => {
            if platform.await_public_retirement() {
                platform.request_worker_stop(pid);
                return shutdown(platform);
            }
            loop""")
    marker = '        poweroff_ok: bool,'
    code = replace_once(code, marker, '        public_retirement: bool,\n' + marker)
    code = replace_once(code, 'waits: VecDeque::new(),', 'public_retirement: false, waits: VecDeque::new(),')
    marker = '        fn wait_worker(&mut self, pid: u32) -> Wait {'
    code = replace_once(code, marker, '''        fn await_public_retirement(&mut self) -> bool {
            if self.public_retirement { self.events.push("public timer"); }
            self.public_retirement
        }
''' + marker)
    marker = '    #[test]\n    fn hardening_and_probe_fail_before_fork_or_session()'
    code = replace_once(code, marker, '''    #[test]
    fn public_timer_retires_without_reading_worker_status() {
        for waits in [vec![], vec![Wait::Interrupted], vec![Wait::Finished], vec![Wait::Failed]] {
            let mut supervisor = Mock::new(Fork::Supervisor(17));
            supervisor.public_retirement = true;
            supervisor.waits = waits.into();
            let pending = supervisor.waits.len();
            assert_eq!(execute(&mut supervisor), 0);
            assert_eq!(supervisor.waits.len(), pending);
            assert_eq!(supervisor.events, vec!["harden", "probe", "fork", "public timer", "stop", "poweroff"]);
        }
    }

''' + marker)
    linux = adapter.read_text()
    marker = "    fn wait_worker(&mut self, pid: u32)"
    linux = replace_once(linux, marker, f"""    fn await_public_retirement(&mut self) -> bool {{
        std::thread::sleep(std::time::Duration::from_secs({seconds}));
        true
    }}

""" + marker)
    controller.write_text(code)
    adapter.write_text(linux)
