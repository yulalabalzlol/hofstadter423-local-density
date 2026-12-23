"""Exact finite checks. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product, accumulate
from random import Random

def differences(A):
    return Counter(a-b for a in A for b in A)

def audit(A, D):
    m, J = len(A), len(D)
    r = differences(A)
    M = sum(r[t] for t in D)
    if not M:
        return 0
    delta, d = Q(M, 2*J), Q(M, 8*m)
    T = sum(v**3 for v in r.values())
    U = sum(r[s]*r[t]*r[s-t] for s in r for t in r)
    P = {t for t in D if r[t] >= delta}
    F = {t for t in r if r[t] >= delta}
    nbr = {a:{i for i in A if a-i in F} for a in A}
    G = {a for a in A if len(nbr[a]) >= d}
    assert 4*sum(a-b in P for a in G for b in G) >= M
    w = {(a,i):d/len(nbr[a]) for a in G for i in nbr[a]}
    assert all(v <= 1 for v in w.values())
    c, multiplicity = Counter(), Counter()
    for a,b,i in product(A,repeat=3):
        multiplicity[a-i,b-i] += 1
        c[a-i,b-i] += w.get((a,i),0)*w.get((b,i),0)
    assert sum(n*n for n in multiplicity.values()) == T
    assert sum(v*v for v in c.values()) <= T
    assert delta**2*sum(r[s-t] for s,t in product(F,repeat=2)) <= U
    assert sum(v*r[s-t]**2 for (s,t),v in c.items()) <= d*T
    X = sum(v*r[s-t] for (s,t),v in c.items())
    q,p = Counter(),Counter()
    for a in G:
        for b in A:
            q[a-b] += 1
            for i in nbr[a]:
                p[i,a-b] += w[a,i]
    assert sum(v*v for v in p.values()) == X
    assert d*d*delta*M/4 <= d*d*sum(v*v for v in q.values()) <= m*X
    assert X**3*delta**2 <= T*T*U*d
    assert M**13 <= 2**26*m**8*J**5*T*T*U
    return 1

def sequence(n):
    a = [1,2]
    sums = set()
    while len(a)<n:
        b = 0
        for t in reversed(a):
            b += t
            sums.add(b)
        a.append(min(t for t in sums if t>a[-1]))
    return a

def main():
    assert __debug__
    count = 0
    for m in range(1,6):
        for A in combinations(range(6),m):
            if A[0]: continue
            shifts = sorted(differences(A))
            for mask in range(1,1<<len(shifts)):
                count += audit(A,{v for j,v in enumerate(shifts) if mask >> j & 1})
    print('Exhaustive normalized small set / nonempty shift subset pairs',count)
    gen = Random(423)
    for _ in range(100):
        A = gen.sample(range(70),gen.randint(3,14))
        D = gen.sample(sorted(differences(A)),gen.randrange(1,len(A)))
        count += audit(A,set(D))
    a = sequence(400)
    assert a[:8] == [1,2,3,5,6,8,10,11]
    S = [0]+list(accumulate(a))
    covered = set(a)
    assert all(v in covered for v in differences(S) if 0<v<=a[-1])
    for t in range(1,8):
        assert a[t**3-1] <= S[4*t**2]
    from bisect import bisect_right, bisect_left
    for x in range(6,a[-1]+1):
        n = bisect_right(S,x)-1
        assert 13*S[n] >= 7*x
        k = bisect_right(S,x//26)-1
        D = sum(x<=2*w and w<=x for w in a)
        assert D >= k+1
        if 8*S[n] < 7*x: continue
        b = bisect_left(S,(3*x+3)//4)-1
        assert b < n
        width = max((n-u)*a[u] for u in range(b,n))
        harmonic = sum(Q(1,i) for i in range(1,n-b+1))
        assert S[n]-S[b] <= width*harmonic
        assert x <= 8*width*harmonic
    print('Grid, window and suffix checks passed.')
    blocks = lags = 0
    for x in range(64,a[-1]+1):
        for e in range(x.bit_length()):
            t = 2**e
            H = [S[i] for i in range(1,len(S)) if 3*x<=4*S[i]<=4*x and t<=a[i-1]<2*t]
            if not H: continue
            for m in range(2,14):
                L = S[:m]
                if 4*L[-1]>x: break
                f = Counter(y-z for y in H for z in L)
                assert all(v in covered and x<=2*v<=2*x for v in f)
                E = 0
                r = differences(L)
                for k in range(1,min(L[-1]//t+1,len(H))):
                    D = {y-z for z,y in zip(H,H[k:])}
                    assert len(D)==len(H)-k
                    E += sum(r[u] for u in D)
                    lags += 1
                    if lags%23==1: count += audit(L,D)
                assert sum(v*v for v in f.values()) == m*len(H)+2*E
                blocks += 1
    print('Total positive-mass checks',count)
    print('Greedy terms',len(a),'last term',a[-1],'blocks',blocks,'lags',lags)
    print('All assertions passed.')
if __name__ == '__main__': main()
