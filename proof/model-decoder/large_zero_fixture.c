// This test entry calls the original musl routine in the selected service ELF.
extern void *linked_fill(void *p, int c, unsigned long n);

int run_zero_cases(void) {
    volatile unsigned char arena[2432] __attribute__((aligned(64)));
    for (unsigned shift = 0; shift < 64; ++shift) {
        unsigned start = 64 + shift;
        for (unsigned j = 0; j < 5; ++j) {
            // Five different counts, including the minimum and both parities.
            unsigned blocks = 3 + j * j;
            unsigned length = 64 * blocks;
            for (unsigned k = 0; k < sizeof(arena); ++k) arena[k] = 0xa5;
            unsigned char *dst = (unsigned char *)&arena[start];
            if (linked_fill(dst, 0, length) != dst) return 1;
            for (unsigned k = 0; k < sizeof(arena); ++k) {
                unsigned char want = k >= start && k < start + length ? 0 : 0xa5;
                if (arena[k] != want) return 2;
            }
        }
    }
    return 0;
}
