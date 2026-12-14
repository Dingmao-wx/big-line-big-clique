"""Exact small-instance checks for the construction in Section 7.
Run with python -B check_construction.py. No input or extra dependencies.
"""
from itertools import combinations, product
from random import Random
from math import comb


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def inside(a, b, c, q):
    u, v, w = det(a, b, q), det(b, c, q), det(c, a, q)
    return min(u, v, w) > 0 or max(u, v, w) < 0


def example(M, k, l):
    # Horizontal unit 1/D, vertical unit 1/D^3, both refined by F.
    D = 40*(k+l)
    F = 10**12
    rng = Random(7921*M + 23*k + l)
    g = (M-1)//2
    def w(t):
        return t*F, t**3*F
    y = [D+i for i in range(k)]
    x = [-8*D//5+j for j in range(l)]
    Q = list(map(w,y))
    O = list(map(w,x))
    A = sorted({w(-a-b) for a,b in product(x,y)})
    assert len(A) == k+l-1
    P = O+A+Q
    for a,b in product(x,y):
        r = w(-a-b)
        assert r in A and w(a)[0]<r[0]<w(b)[0] and det(w(a),r,w(b))==0

    # Perturb only a tiny amount around a downward shift of 1/D^3.
    groups = [[] for _ in Q]
    for q,group in zip(Q,groups):
        for _ in range(g):
            for attempt in range(100):
                z = q[0]+rng.randint(-50000,50000), q[1]-F+rng.randint(-50000,50000)
                if all(det(a,b,z)!=0 for a,b in combinations(P,2)):
                    group.append(z)
                    P.append(z)
                    break
            else:
                raise AssertionError("failed to pick off-line perturbation")
    assert len(set(P))==len(P)==(g+2)*k+2*l-1
    # Equivalent to testing no four collinear, with integer determinants.
    assert max(sum(det(a,b,p)==0 for p in P) for a,b in combinations(P,2)) <= 3
    for i,j,h in combinations(range(k),3):
        for a,b,c in product(groups[i],groups[j],groups[h]):
            assert inside(a,b,c,Q[j])
    for i,j in combinations(range(k),2):
        for v,a,b in product(O+A,groups[i],groups[j]):
            assert inside(v,a,b,Q[i])
    assert (M-g)*(g+2)==(M+2)**2//4
    assert len(O+A)-1==k+2*l-2
    return len(P), comb(k,3)*g**3 + (k+2*l-1)*comb(k,2)*g*g


if __name__=="__main__":
    count, tests = 0, 0
    for M in (1,2,3,4,5,6,7,8,9,10,11,17):
        for k,l in ((5,2),(9,3),(12,4)):
            n, cases = example(M,k,l)
            count += 1
            tests += cases
    print(f"Verified {count} configurations and {tests} strict triangle containments.")
