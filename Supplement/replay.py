"""A second check of Lemma 2 that starts from the sizes of the removals.

The pairs of types that match are found by arithmetic modulo P. The matches
and the candidates that are computed in verify.py are not used.
"""
from itertools import combinations_with_replacement
from verify import splits, digit, data, P, N, B, D, R, C, U, reg, ctrl

def pair(a,b):
    return tuple(sorted((a,b)))

def nearby(start,count):
    # All i in [0,count) for which start+iD is within 4N of a multiple of P.
    # Since 8N < D, there is at most one such i for each multiple.
    for a in range((start-4*N+P-1)//P,(start+(count-1)*D+4*N)//P+1):
        i = (a*P-4*N-start+D-1)//D
        if 0 <= i < count and abs(start+i*D-a*P) <= 4*N:
            yield i

def A(j):
    return R(j),j

def run():
    assert D > 8*N
    Z = (0,0)
    outputs = {s:{h} for s,h in ctrl}
    want = set()
    for r,q in ctrl:
        want.add((497*P+r-R(r),pair(Z,A(r))))
    for i,(a,b,f,t) in reg.items():
        outputs[a],outputs[b] = {f},{f,t}
        if i in (1,2,3):
            want.add(((C(i)-53)*P+a-R(a),pair(A(a),Z)))
            want.add(((C(i)-12)*P+b-R(b),pair(A(b),Z)))
    for (x,u,y,v),r,(p,q) in zip(data["copies"],
            [s for a,b,_,_ in reg.values() for s in (a,b)],
            [(2,2),(1,3),(6,2),(1,1),(6,6),(1,2),(3,3),(1,2)]):
        outputs[x],outputs[y] = {u},{v}
        shift = 750 if r in [a for a,_,_,_ in reg.values()] else 798
        assert u^v == r
        want.add((shift*P+r-x-y,pair((x,u),(y,v))))
        for s,z in [(x,p),(y,q)]:
            _,b,_,t = reg[z]
            want.add((98*P+s-b-R(s^t),pair((b,t),A(s^t))))
    assert len(want)==38 and len(outputs)==32
    small = [Z]+[(r,h) for r,H in outputs.items() for h in H]
    assert all(0<=r<N and 0<=h<N for r,h in small)
    minima = {(r,h) for r,H in outputs.items() for h in range(max(H)) if h not in H}
    assert len(minima)==93381
    got = set()
    supplied = set()
    # The values w of the shifted exceptions lie in B/4 + [0,delta] modulo B,
    # and 2*(w & s) lies in [0,2*delta] or in B/2 + [0,2*delta].
    delta = (R(N-1)%B)-B//4
    assert 0 < delta == (N-2)*(D-B) < B//4
    assert P%B == 0
    for k in splits:
        assert digit(k)==4 and k%2
        # A shifted exception with the value w and an ordinary value s hit the
        # residue only if (k+D+2*(w & s)) % P == 0.
        a = (-k-D)%B
        assert a>2*delta and not (B//2<=a<=B//2+2*delta)
        assert (k+R(1)+D)%P
        # Two heaps of types A(j), or one of them and the exception with value 0.
        assert not list(nearby(k+2*R(1),2*N-5))
        # One of the types in small and the exception with value 0.
        assert min((k+R(1))%P,(-k-R(1))%P)>4*N
        # Find the types that one heap can have if the value of the split is a
        # high value at an output residue.
        donors = []
        if min(k%P,(-k)%P)<=4*N:
            for (s,h),(t,v) in combinations_with_replacement(small,2):
                if (s+t+k)%P == h^v:
                    got.add((k,pair((s,h),(t,v))))
            donors += small
        for offset in nearby(k+R(1),N-2):
            j = offset+1
            r = R(j)
            for s,h in small:
                if (r+s+k)%P == j^h:
                    got.add((k,pair((r,j),(s,h))))
            donors.append((r,j))
        for s,h in donors:
            # For each output residue r the residue w of the other heap is
            # determined. To show that a value is available, only heaps in the
            # opening or of the fixed types are used.
            if (s,h) == Z:
                size = P
            elif (s,h) in ctrl:
                size = 500*P+s
            elif s >= N:
                size = 2*P+s
            else:
                size = None
            for r,H in outputs.items():
                w = (r-k-s)%P
                if w>=N:
                    continue
                v = h^w
                assert v not in H
                if size is None or v>=max(H):
                    continue
                # The first block with a high value is 500 for the fixed types
                # and 8950 at the other residues.
                first = 500 if r in control_residues else C(1)-50
                rest = first*P+r-k-size
                if rest <= 96*P:
                    continue
                if w in outputs:
                    if first != 500 or rest+9*P>=500*P:
                        continue
                supplied.add((r,v))
    assert got == want
    assert supplied == minima
    print("Found the",len(got),"matches. All",len(supplied),"requested high values are available.")

control_residues = {s for s,q in ctrl}
if __name__ == "__main__":
    run()
