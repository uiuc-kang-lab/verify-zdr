// Linked only into the local private_completion integration test.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::io::{self, Read, Write};

struct CountAllocations;

thread_local! {
    static COUNT: Cell<Option<usize>> = const { Cell::new(None) };
}

fn note_alloc() {
    COUNT.with(|c| {
        if let Some(n) = c.get() { c.set(Some(n + 1)); }
    });
}

unsafe impl GlobalAlloc for CountAllocations {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note_alloc();
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        note_alloc();
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        note_alloc();
        unsafe { System.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: CountAllocations = CountAllocations;

pub fn start() { COUNT.with(|c| assert!(c.replace(Some(0)).is_none())); }
pub fn finish(expected: usize) { COUNT.with(|c| assert_eq!(c.replace(None), Some(expected))); }

pub struct FirstWrite<'a, T> { pub stream: &'a mut T, pub reached: bool }

impl<T: Write> Write for FirstWrite<'_, T> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if !self.reached {
            finish(0);
            self.reached = true;
        }
        self.stream.write(bytes)
    }
    fn flush(&mut self) -> io::Result<()> { self.stream.flush() }
}

impl<T: Read> Read for FirstWrite<'_, T> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> { self.stream.read(bytes) }
}
