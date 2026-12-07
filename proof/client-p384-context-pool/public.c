/* Public scratch descriptors only. Exercise the original code and allocator. */
typedef __UINTPTR_TYPE__ uptr;
extern void *BN_CTX_new(void), *BN_CTX_secure_new(void), *BN_CTX_get(void *);
extern void BN_CTX_start(void *), BN_CTX_end(void *), BN_CTX_free(void *);
extern long write(int, const void *, uptr);

static uptr pointer(const void *base, unsigned offset) {
    uptr out;
    __builtin_memcpy(&out, (const unsigned char *)base + offset, sizeof(out));
    return out;
}

static unsigned field(const void *base, unsigned offset) {
    unsigned out;
    __builtin_memcpy(&out, (const unsigned char *)base + offset, sizeof(out));
    return out;
}

static int exercise(unsigned used, unsigned secure) {
    void *ctx = secure ? BN_CTX_secure_new() : BN_CTX_new();
    if (!ctx) return 0;
    BN_CTX_start(ctx);
    for (unsigned i = 0; i < used; i++)
        if (!BN_CTX_get(ctx)) return 0;
    uptr old_tail = pointer(ctx, 16);
    unsigned capacity = field(ctx, 28);
    BN_CTX_start(ctx);
    void *a = BN_CTX_get(ctx);
    void *b = BN_CTX_get(ctx);
    uptr tail = pointer(ctx, 16);
    if (!a || !b || a == b || field(ctx, 24) != used + 2 ||
        field(ctx, 48) != used + 2 || field(ctx, 28) != capacity + 16 ||
        field(ctx, 40) != 2 || tail == old_tail || pointer(ctx, 8) != tail)
        return 0;
    if (old_tail && pointer((void *)old_tail, 392) != tail) return 0;
    if (pointer((void *)tail, 384) != old_tail || pointer((void *)tail, 392) != 0)
        return 0;
    if (used == capacity) {
        if ((uptr)a != tail || (uptr)b != tail + 24) return 0;
    } else if ((uptr)a != old_tail + 15 * 24 || (uptr)b != tail) return 0;
    for (unsigned i = 0; i < 16; i++) {
        const void *n = (const void *)(tail + i * 24);
        if (pointer(n, 0) || field(n, 8) || field(n, 12) || field(n, 16) ||
            field(n, 20) != secure * 8) return 0;
    }
    BN_CTX_end(ctx);
    if (field(ctx, 48) != used || field(ctx, 40) != 1) return 0;
    BN_CTX_start(ctx);
    if (BN_CTX_get(ctx) != a || BN_CTX_get(ctx) != b) return 0;
    BN_CTX_end(ctx);
    BN_CTX_end(ctx);
    BN_CTX_free(ctx);
    return 1;
}

int run_case(void) {
    unsigned char completed = 0;
    for (unsigned secure = 0; secure <= 1; secure++) {
        for (unsigned used = 0; used <= 64; used++) {
            if (used % 16 != 0 && used % 16 != 15) continue;
            if (!exercise(used, secure)) return 2;
            completed++;
        }
    }
    return write(1, &completed, 1) == 1 ? 0 : 3;
}
