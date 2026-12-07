"""Stage the fixed-cap record profile for the existing authenticated offer path."""
LEGACY = r'confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0'
PADDED = LEGACY.replace('/v1', '/padded-v1')


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError('changed configuration encoder: ' + old)
    return source.replace(old, new)


def stage_preimage(source_text):
    source = once(source_text, f'CONFIGURATION: &[u8; 59] = b"{LEGACY}"',
                  f'CONFIGURATION: &[u8; 66] = b"{PADDED}"')
    before, fragment = source.split('pub fn configuration(', 1)
    func, after = fragment.split('pub fn binding(', 1)
    for old, new in [('out: [u8; 99]', 'out: [u8; 106]'), ('[0u8; 99]', '[0u8; 106]'),
                     ('[..], 59, NOISE', '[..], 66, NOISE'), ('[..], 91, request', '[..], 98, request'),
                     ('[..], 95, response', '[..], 102, response')]:
        func = once(func, old, new)
    return before + 'pub fn configuration(' + func + 'pub fn binding(' + after
