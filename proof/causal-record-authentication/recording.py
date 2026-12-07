"""Check fixed public first-record bytes and the order of a small annotated capture."""
from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

KEY = bytes(range(32))
OTHER_KEY = bytes(32)
A = bytes.fromhex("68cd205dc48586b77a132f158f312b4497c3976faa9d08b07cea16cbaabfd7511b9f51")
B = bytes.fromhex("68cd205dc48586a27602330fcb633c429bde819124dd65a32046d9186e5f88b47c2bf2a6")
EMPTY_TAG = bytes.fromhex("4eb972c9a8fb3a1b382bb4d36f5ffad1")


def read(key, record):
    try:
        return ChaCha20Poly1305(key).decrypt(bytes(12),record,b"")
    except InvalidTag:
        return None


def check():
    assert read(KEY,A)==b"public first record" and read(KEY,B)==b"public second record"
    assert read(OTHER_KEY,EMPTY_TAG)==b"" and read(KEY,b"")==None
    # (session, direction, key, action, captured request/returned record).
    rows=[
        (1,True,OTHER_KEY,"returned",EMPTY_TAG),
        (1,False,KEY,"open",b""),
        (1,True,KEY,"returned",A),
        (2,False,KEY,"open",A),
        (2,True,KEY,"open",B),
        (3,False,KEY,"returned",B),
        (3,True,KEY,"open",B),
        (3,False,KEY,"expose",b""),
    ]
    outcomes=[]
    for cut in [2,4,5,7,8]:
        previous={}
        exposed=False
        accepted=[]
        queries=[]
        for at,(session,direction,key,action,data) in enumerate(rows[:cut]):
            if key!=KEY:
                continue
            queries.append(at)
            if action=="returned":
                previous.setdefault(data,[]).append((at,session,direction))
            elif action=="open":
                if read(KEY,data) is not None:
                    source=previous.get(data,[])
                    accepted.append((at,[i for i,_,_ in source],not source and not exposed))
            else:
                exposed=True
        outcomes.append((queries,accepted,exposed))
    assert outcomes[0]==([1],[],False)
    assert outcomes[1][1]==[(3,[2],False)]
    assert outcomes[2][1][-1]==(4,[],True)
    assert outcomes[3][1]==[(3,[2],False),(4,[],True),(6,[5],False)]
    assert outcomes[4][0]==list(range(1,8)) and outcomes[4][2] and not outcomes[3][2]
    return {"public_records_opened":3,"stopped_prefixes":5,"rejected_openings":1,
            "cross_role_prior_return":[2,3],"accepted_before_later_encryption":[4,5],
            "late_exposure":7}
