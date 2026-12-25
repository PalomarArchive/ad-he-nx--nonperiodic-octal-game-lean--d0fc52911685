"""The computation of Lemma 2, and a function that returns the digits of the game."""
import json
from itertools import combinations_with_replacement
from pathlib import Path
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active")

m = 2048
N = 512*m
B = 2**52
P = N*B
L = 8*N+1
D = B+L
U = B//16

def R(j):
    return j*B+B//4+(j-1)*L

def C(n):
    return 10000*n-1000

data = json.loads(Path(__file__).with_name("certificate.json").read_text())
I = (1, 2, 3, 6)
assert [row[0] for row in data["registers"]] == list(I)
reg = {i: (a,b,f,t) for i,a,b,f,t in data["registers"]}
sides = [(2,2),(1,3), (6,2),(1,1), (6,6),(1,2), (3,3),(1,2)]
masks = data["masks"]
ctrl = [((256+16*l)*m+(w%2), 4*m+w) for l,w in enumerate(masks)]
assert len(masks) == len(data["copies"]) == 8
assert all(0 <= w < m for w in masks)
outputs = {}
copies = []
long_steps = set()
for i,(a,b,f,t) in reg.items():
    assert 0 < f < t < m and t%2 == b%2
    outputs[a] = (f,)
    outputs[b] = (f,t)
    long_steps.add(50*P+b-a)
    for d,r in enumerate([a,b]):
        z = 2*I.index(i)+d
        x,u,y,v = data["copies"][z]
        assert u^v == r
        for s,h,ind in zip((x,y),(u,v),sides[z]):
            outputs[s] = (h,)
            copies.append((s,h,ind))
assert len(long_steps) == 4
assert len(outputs) == 24
assert all(0 < r < 3*m and 0 < h < m for r,H in outputs.items() for h in H)
assert len({h for H in outputs.values() for h in H}) == 24
for s,h in ctrl:
    outputs[s] = (h,)
assert len(outputs) == 32
assert len({h for H in outputs.values() for h in H}) == 32
assert all(0 < s < N and 0 < h < N for s,H in outputs.items() for h in H)
assert P == 2**72 and (N-1)*L < B//500 and R(N-1) < P
assert R(1) > D and R(N-1)+D > P
assert all(49*P < k < 51*P and 0 < abs(k-50*P) < m for k in long_steps)
Z = (0,0)
live = [(r,h) for r,H in outputs.items() for h in H]
small = [Z]+live

# The matches of the S removals, sorted by c, and the numbers c excluded by (4).
def pair(A,B):
    return tuple(sorted((A,B)))

hits = {}
for (s,h),(r,g) in combinations_with_replacement(small,2):
    hits.setdefault((h^g)-s-r, []).append(((s,h),(r,g)))
denied = {r-s-(h^v) for s,h in small for r,v in live}

@lru_cache(None)
def T_checks(j):
    coll = {}
    for s,h in small:
        coll.setdefault((j^h)-s, []).append((s,h))
    return coll, {r-(j^v) for r,v in live}

def clean(j,c):
    if j == 0:
        return c not in hits and c not in denied
    coll,bad = T_checks(j)
    return c not in coll and c not in bad and not (j == 2 and c == 0)

def split(e,j,c):
    return e*P+c-(R(j) if j else 0)

def check(e,j,c,expected=None):
    assert e >= 98 and abs(c) < N
    k = split(e,j,c)
    assert 96*P < k < 30000*P and k%2 == 1
    if j:
        assert 2 <= j <= N-2 and (j,c) != (2,0)
        coll,bad = T_checks(j)
        assert c not in bad
        assert coll.get(c,[]) == ([] if expected is None else [expected])
    else:
        assert c not in denied
        assert [pair(*p) for p in hits.get(c,[])] == ([] if expected is None else [expected])
    return k

def main_splits():
    for s,h in ctrl:
        yield check(497,s,s,Z)
    for i,(a,b,f,t) in reg.items():
        if i != 6:
            yield check(C(i)-53,a,a,Z)
            yield check(C(i)-12,b,b,Z)
        for d,r in enumerate([a,b]):
            z = 2*I.index(i)+d
            x,u,y,v = data["copies"][z]
            yield check([750,798][d],0,r-x-y,pair((x,u),(y,v)))
            for s,ind in zip((x,y),sides[z]):
                _,b0,_,t0 = reg[ind]
                yield check(98,s^t0,s-b0,(b0,t0))

def padding(r,h):
    if (r-h)%2 == 0:
        for w in masks:
            j = 32*m+w
            c = r-(j^h)
            if clean(j,c):
                assert (j^h) not in outputs and (j^h) != 0
                return j,c
    elif r >= 256*m:
        assert clean(0,r-h)
        return 0,r-h
    else:
        for s,q in ctrl:
            c = r-s-(q^h)
            if clean(0,c):
                assert (q^h) not in outputs and (q^h) != 0
                return 0,c
    raise AssertionError((r,h))

def pad_splits():
    for r,H in outputs.items():
        for h in range(max(H)):
            if h not in H:
                j,c = padding(r,h)
                yield check(100,j,c)

def whole(k):
    return 0 < k < 16*P and k != P+R(1) and (k == P or k%P != 0)

def subtract(k):
    b,d = divmod(k,P)
    if d == 0:
        return False
    if 0 <= b < 8:
        return (b,d) != (1,D) and (d != P-D or b < 2)
    if b in (30,60):
        return d not in (P-D,P-R(1))
    return k in long_steps

aux = {100*P-D-2*U, 100*P-D-3*R(1)}
assert all(k%2 and k > 96*P for k in aux)
main = list(main_splits())
pads = list(pad_splits())
assert len(set(main)) == len(main) == 38
assert set(main).isdisjoint(pads)
assert aux.isdisjoint(main+pads)
splits = aux | set(main) | set(pads)

def digit(k):
    """The digit d_k for k >= 0."""
    return int(whole(k))+2*int(subtract(k))+4*int(k in splits)

def timing():
    # The label f occurs at a and at b. Only the step of 50 blocks connects them.
    for i,(a,b,f,t) in reg.items():
        for df in range(-50,-40):
            for dg in range(-9,1):
                assert subtract((dg-df)*P+b-a) == (df == -50 and dg == 0)
    # No move to a single heap removes a multiple of P.
    assert not any(subtract(x*P) for x in range(63))
    assert 98+2 == 100 and 497+1+2 == 500 and 497+9+3 == 509
    for i in I:
        assert C(i)-53+1+2 == C(i)-50
        assert C(i)-12+9+3 == C(i)
    for n in (1,2,6,16):
        for r in (1,2,6,16):
            assert C(n)+C(r)+200+750 == C(n+r)-50
            assert C(n)+C(r)+202+798 == C(n+r)

if __name__ == "__main__":
    timing()
    assert digit(0) == 0 and digit(max(splits)) == 4
    print("All checks passed.")
    print("Output residues:", len(outputs))
    print("Main removals:",len(main), "requests:",len(pads))
    print("Elements of K:",len(splits))
    print("Largest index of a nonzero digit:",max(splits))
