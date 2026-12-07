"""Decode public workers' runtime categories from an already authenticated WRC1 report."""
MEMPCPY = ("other", "sse2", "sse2_erms", "avx", "avx_erms", "avx_rtm", "avx_erms_rtm",
           "avx512_no_vzeroupper", "avx512", "avx512_erms", "evex", "evex_erms")
STRCHRNUL = ("other", "sse2", "avx2", "avx2_rtm", "evex")


def classes(inner):
    if len(inner) != 4112 or inner[:4] != b"WRC1" or inner[4] > 7:
        raise ValueError("wrong worker census header")
    version, (copy, search, flags, shape) = inner[5], inner[12:16]
    if inner[4]:
        if version or copy or search or flags or shape:
            raise ValueError("runtime classes on unsuccessful census")
        return None
    if version != 1 or copy >= len(MEMPCPY) or search >= len(STRCHRNUL) or flags >> 7 or shape >> 2:
        raise ValueError("invalid worker runtime classes")
    names = ("main_id_one", "needs_altstack", "page_4096", "minsig_3632", "rseq_size_28",
             "rseq_offset_negative_256", "rseq_cpu_nonnegative")
    result = dict(zip(names, [bool(flags & (1 << i)) for i in range(7)]))
    return dict(result, main_guard_leaf=bool(shape & 1), aux_prefix_33_51_minsig_3632=bool(shape & 2),
                mempcpy=MEMPCPY[copy], strchrnul=STRCHRNUL[search],
                matches_sampled_evex_fields=(copy, search, flags, shape) == (11, 4, 127, 3))
