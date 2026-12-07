"""Install the atomic slot into both ordinary release callbacks and their controls."""
from pathlib import Path
import shutil


def install(dest, replace):
    examples = dest / "tee/nitro/examples"
    roles = dest / "tee/nitro/src/bin"
    controls = examples / "check_public_dispatcher/dispatcher.rs"
    for path in [roles / role / "dispatcher.rs" for role in ("client_checkpoint","genuine_checkpoint")] + [controls]:
        shutil.copyfile(Path(__file__).with_name("atomic_release_slot.rs"),path.with_name("atomic_release_slot.rs"))
        replace(path, ", sync::Mutex", "")
        replace(path, "pub(super) const RELEASE_DELAY_NS", '#[path="atomic_release_slot.rs"] mod slot;\n\n'
                "pub(super) const RELEASE_DELAY_NS")
        replace(path, "bit:Mutex<Option<u8>>", "bit:slot::ReleaseSlot")
        replace(path, "bit:Mutex::new(None)", "bit:slot::ReleaseSlot::new()")
        replace(path, '''        let mut slot=self.bit.lock().map_err(|_| io::Error::other("release latch poisoned"))?;
        if bit>1 || slot.is_some() || monotonic_ns()?>=self.target''',
                "        if bit>1 || monotonic_ns()?>=self.target || !self.bit.publish(bit)")
        replace(path, "        *slot=Some(bit);\n", "")
        replace(path, '''self.bit.try_lock().map_err(|_| io::Error::other("release latch unavailable"))?''',
                "self.bit.take()")
    replace(controls, '''    let held=d.bit.lock().unwrap();
    assert!(d.dispatch(timer,&tx).is_err());
    drop(held);''', '''    assert_eq!(d.bit.take(),Some(1));
    assert!(!d.bit.publish(0));
    assert!(d.dispatch(timer,&tx).is_err());''')
    replace(examples/"check_latch_clock/main.rs", "        publisher.join().unwrap()?;\n        let mut bytes",
            "        assert_eq!(publisher.join().unwrap().is_err(),probe_first);\n        let mut bytes")
