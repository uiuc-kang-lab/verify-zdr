"""Independent public attempt-event-v1 encoder and decoder. Integers are exact.

Each event is the original result byte followed by one self-delimiting term.
Canonical terms use nil (0), octet (1), little-endian u128 (2), digest32 (3),
unary (4), and binary (5). An array splits at floor(n/2); a singleton uses
unary and an empty array uses nil. Field tuples use ordered binary products.
The public JSON schema is shared with recorded_setup_export_json.rs.
"""
import argparse
import json

from setup_population_certificate_data import array, exact_json, fields, load_json, natural


class Invalid(ValueError):
    """A wire or JSON field lies outside the canonical public format."""


NIL=(0,)


def octet(x):
    if natural(x,"octet")>255:raise Invalid("octet outside range")
    return (1,x)


def number(x):
    if natural(x,"word")>=1<<128:raise Invalid("u128 outside range")
    return (2,x)


def bounded(value,bits):
    if natural(value,"unsigned integer")>=1<<bits:raise Invalid(f"value outside u{bits}")
    return number(value)


def binary(value,length=None):
    if type(value) is not str:raise Invalid("byte string must be hexadecimal")
    try:out=bytes.fromhex(value)
    except ValueError as exc:raise Invalid("invalid hex") from exc
    if value!=out.hex() or (length is not None and len(out)!=length):raise Invalid("noncanonical hex or byte count")
    return out


def digest(x):return (3,binary(x,32))
def unary(x):return (4,x)
def pair(x,y):return (5,x,y)
def quad(a,b,c,d):return pair(pair(a,b),pair(c,d))


def sequence(xs,encode):
    def at(lo,hi):
        if lo==hi:return NIL
        if hi==lo+1:return unary(encode(xs[lo]))
        mid=lo+(hi-lo)//2
        return pair(at(lo,mid),at(mid,hi))
    return at(0,len(xs))


def blob(x):return sequence(binary(x),octet)


def vector(xs,n,f):
    if type(xs) is not list or len(xs)!=n:raise Invalid(f"expected an array with {n} entries")
    return quad(*(f(x) for x in xs))


def claim(c):
    fields(c,('context','challenge','key','deployment','request','response','binding'),'claim')
    return quad(pair(bounded(c['context'],64),digest(c['challenge'])),pair(digest(c['key']),vector(c['deployment'],4,digest)),
                pair(bounded(c['request'],32),bounded(c['response'],32)),digest(c['binding']))


def arguments(a):
    array(a,"arguments")
    if not a:raise Invalid("missing argument tag")
    tag,*v=a
    if tag=='unit' and not v:return NIL
    if tag=='prologue' and len(v)==3:return pair(octet(0),quad(blob(v[0]),blob(v[1]),blob(v[2]),NIL))
    if tag=='peer' and len(v)==2:return pair(octet(1),pair(digest(v[0]),blob(v[1])))
    if tag=='send' and len(v)==3 and type(v[1]) is bool:return pair(octet(2),quad(blob(v[0]),octet(int(v[1])),bounded(v[2],64),NIL))
    if tag=='receive' and len(v)==2:return pair(octet(3),pair(bounded(v[0],64),blob(v[1])))
    raise Invalid("invalid arguments")


def packet(p):
    fields(p,('call','address','args','reply'),'packet');c=array(p['call'],'call')
    if len(c)!=3 or natural(c[0],"channel")>=10:raise Invalid("invalid call")
    bounded(c[1],64);bounded(c[2],64)
    address=array(p['address'],"address")
    if len(address)!=4 or natural(address[0],"address tag")>3 or any(address[i]!=0 for i in range(address[0]+1,4)):
        raise Invalid("invalid tagged address or padding")
    reply=NIL if p['reply'] is None else unary(blob(p['reply']))
    return quad(vector(c+[0],4,number),vector(p['address'],4,number),arguments(p['args']),reply)


def order(o):
    if type(o) is not list or len(o)!=2:raise Invalid("expected command and action")
    cmd,act=o
    a,b=vector(cmd,4,number),vector(act,4,number)
    if (cmd[0]>3 or cmd[1]>=10 or cmd[2]>=1<<64 or cmd[3]>2
            or (cmd[0]<=1 and cmd[1]!=0) or (cmd[0]<3 and cmd[3]!=0) or (cmd[0]==0 and cmd[2]!=0)):
        raise Invalid("invalid command tag or padding")
    if (act[0]>3 or act[1]>=10 or act[2]>=1<<64 or act[3]>=1<<64
            or (act[0]!=3 and (act[1]!=0 or act[3]!=0)) or (act[0] in (0,2) and act[2]!=0)):
        raise Invalid("invalid action tag or padding")
    return pair(a,b)


def write_term(t):
    buf=bytearray();todo=[t]
    while todo:
        a=todo.pop();tag=a[0];buf.append(tag)
        if tag==1:buf.append(a[1])
        elif tag==2:buf.extend(a[1].to_bytes(16,'little'))
        elif tag==3:buf.extend(a[1])
        elif tag==4:todo.append(a[1])
        elif tag==5:todo.extend((a[2],a[1]))
    return bytes(buf)


def encode_attempt(a):
    exact_json(a);fields(a,('request','result','offer','orders','packets'),'attempt')
    r=a['request'];fields(r,('challenge','deployment','request','response'),'request')
    req=quad(blob(r['challenge']),vector(r['deployment'],4,digest),bounded(r['request'],32),bounded(r['response'],32))
    off=a['offer']
    if off is None:o=NIL
    else:
        fields(off,('claim','bytes'),'offer');o=pair(claim(off['claim']),blob(off['bytes']))
    tag=natural(a['result'],'result')
    if tag>18:raise Invalid("invalid result")
    root=quad(req,o,sequence(array(a['orders'],'orders'),order),sequence(array(a['packets'],'packets'),packet))
    return (bytes([tag])+write_term(root)).hex()


def read_term(data):
    # Iterative even for rejected inputs; no recursive wire parser.
    pending=[];pos=0
    while pos<len(data):
        tag=data[pos];pos+=1
        if tag in (4,5):
            pending.append([tag]);continue
        count={0:0,1:1,2:16,3:32}.get(tag)
        if count is None or count>len(data)-pos:raise Invalid("truncated or invalid term")
        b=data[pos:pos+count];pos+=count
        x=NIL if tag==0 else (tag,b[0] if tag==1 else int.from_bytes(b,'little') if tag==2 else b)
        while pending:
            frame=pending[-1];frame.append(x)
            if len(frame)!=(2 if frame[0]==4 else 3):break
            x=tuple(pending.pop())
        else:
            if pos!=len(data):raise Invalid("trailing event bytes")
            return x
    raise Invalid("unterminated event")


def atom(t,tag):
    if t[0]!=tag:raise Invalid("wrong field term")
    return t[1]


def pair_of(t):
    if t[0]!=5:raise Invalid("expected a pair")
    return t[1:]


def four_of(t):
    a,b=pair_of(t)
    return (*pair_of(a),*pair_of(b))


def items(t):
    stack=[t];out=[]
    while stack:
        x=stack.pop()
        if x==NIL:continue
        if x[0]==4:out.append(x[1])
        elif x[0]==5:stack.extend((x[2],x[1]))
        else:raise Invalid("invalid list")
    return out


def data(t):return bytes(atom(x,1) for x in items(t)).hex()
def key(t):return atom(t,3).hex()
def words(t):return [atom(x,2) for x in four_of(t)]
def depts(t):return [key(x) for x in four_of(t)]


def read_offer(t):
    if t==NIL:return None
    c,b=pair_of(t);a,d,r,h=four_of(c);ctx,nonce=pair_of(a);pk,dep=pair_of(d);req,resp=pair_of(r)
    return {'claim':dict(context=atom(ctx,2),challenge=key(nonce),key=key(pk),deployment=depts(dep),
                         request=atom(req,2),response=atom(resp,2),binding=key(h)),'bytes':data(b)}


def read_args(t):
    if t==NIL:return ['unit']
    tag,body=pair_of(t);code=atom(tag,1)
    if code==0:
        a,b,c,pad=four_of(body)
        if pad!=NIL:raise Invalid("nonzero padding")
        return ['prologue',data(a),data(b),data(c)]
    if code==1:
        a,b=pair_of(body);return ['peer',key(a),data(b)]
    if code==2:
        a,b,c,pad=four_of(body);flag=atom(b,1)
        if flag>1 or pad!=NIL:raise Invalid("invalid send flag or padding")
        return ['send',data(a),bool(flag),atom(c,2)]
    if code==3:
        a,b=pair_of(body);return ['receive',atom(a,2),data(b)]
    raise Invalid("invalid argument variant")


def read_packet(t):
    c,a,b,r=four_of(t);cs=words(c)
    if cs[3]!=0:raise Invalid("nonzero call padding")
    return dict(call=cs[:3],address=words(a),args=read_args(b),reply=None if r==NIL else data(atom(r,4)))


def decode_event(value):
    raw=binary(value)
    if len(raw)<2 or raw[0]>18:raise Invalid("absent or invalid attempt result")
    root=read_term(raw[1:]);req,o,orders,packets=four_of(root)
    nonce,d,r,s=four_of(req)
    a={'request':dict(challenge=data(nonce),deployment=depts(d),request=atom(r,2),response=atom(s,2)),
       'result':raw[0],'offer':read_offer(o),'orders':[[words(x) for x in pair_of(t)] for t in items(orders)],
       'packets':[read_packet(t) for t in items(packets)]}
    if encode_attempt(a)!=value:raise Invalid("noncanonical event shape")
    return a


def reason(history,horizon):
    n=natural(horizon,"horizon")
    attempts=[decode_event(x) for x in array(history,"history")]
    if len(attempts)>n or any(a['result']!=18 for a in attempts[:-1]):raise Invalid("unreachable history")
    if attempts and attempts[-1]['result']!=18:return 'Terminal'
    return 'Limit' if len(attempts)==n else 'Policy'


if __name__=='__main__':
    cli=argparse.ArgumentParser(description="Encode a public attempt JSON or decode its canonical event")
    cli.add_argument("mode",choices=("encode","decode"));cli.add_argument("input",help="input JSON file")
    opts=cli.parse_args();value=load_json(opts.input)
    print(json.dumps(encode_attempt(value) if opts.mode=='encode' else decode_event(value),indent=2,sort_keys=True))
