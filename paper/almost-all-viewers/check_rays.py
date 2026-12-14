"""Finite examples for the ray arguments in Theorems 9--11.
Only standard-library integer and rational arithmetic. These tests do not
establish the asymptotic assertions. Run with python -B check_rays.py.
"""
from fractions import Fraction as F
from itertools import product


def words():
    # Truncate each column after two points. Any extra point is tracked
    # separately by F in the text.
    seen = 0
    for size in range(8):
        for transitions in product(((0, 1), (0, 2), (1, 1), (1, 2), (2, 2)), repeat=size):
            old = [i for i, (a, b) in enumerate(transitions) if a]
            w0 = [a for a, b in transitions if a]
            w1 = [b for a, b in transitions]
            def near(word, j):
                return sum(a == b == j for a, b in zip(word, word[1:]))
            ss0, ss1, dd1 = near(w0, 1), near(w1, 1), near(w1, 2)
            assert dd1 <= ss1 + w1.count(2)-w1.count(1)+1
            h, j = transitions.count((1, 2)), transitions.count((0, 2))
            e0, e1 = (v.count(2)-v.count(1) for v in (w0, w1))
            assert sum(w1)-sum(w0) == 3*h+3*j+e0-e1
            groups = set()
            for a, i, b in zip(old, old[1:], old[2:]):
                if (transitions[i] == (1, 2) and transitions[a][0] == transitions[b][0] == 2
                    and a+2 == i == b-2 and w1[i-1] == w1[i+1] == 1):
                    assert not groups.intersection((i-1, i, i+1))
                    groups.update((i-1, i, i+1))
            assert h-len(groups)//3 <= 2+2*ss0+2*j+2*dd1+2*ss1
            seen += 1
    print('Two-layer words checked:', seen)


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])


def inside(p, vs):
    # Every vertex of these tests is in a two-dimensional configuration.
    # Membership includes the boundary.
    from itertools import combinations
    for a, b, c in combinations(vs, 3):
        if not det(a, b, c):
            continue
        signs = (det(a, b, p), det(b, c, p), det(c, a, p))
        if min(signs) >= 0 or max(signs) <= 0:
            return True
    return False


def bridges():
    count = equal = intact = 0
    for xs in ((-6,-4,-2,1,3,8), (-9,-6,-1,2,5,7), (-8,-7,-1,1,7,8)):
        q, parent = (0, 0), (0, -6)
        u, v = (xs[1], -8), (xs[4], -9)
        for b0, b1, h1, h2 in product(range(-5, 6), range(-5, 6), range(1, 7), range(1, 7)):
            prev, nxt, l, r = (xs[0], b0), (xs[5], b1), (xs[2], h1), (xs[3], h2)
            side_r, side_l = det(prev, r, q), det(l, nxt, q)
            plus, minus = (u, parent, r, v), (u, l, parent, v)
            clean_r = not (inside(q, plus) or inside(l, plus))
            clean_l = not (inside(q, minus) or inside(r, minus))
            if side_r >= 0:
                assert clean_r
            if side_l >= 0:
                assert clean_l
            equal += (side_r == 0) + (side_l == 0)
            if not clean_r and not clean_l and inside(q, (prev, l, r, nxt)):
                assert det(prev, nxt, q) >= 0
                assert min(det(prev, nxt, l), det(prev, nxt, r)) > 0
                intact += 1
            count += 1
    assert intact and equal
    print('Local configurations, boundary cases, surviving bridges:', count, equal, intact)


def chains():
    count = ties = 0
    for xs in ((1,2,3,4,5,6), (1,4,6,7,9,12), (2,3,4,8,10,11)):
        for heights in product(range(1, 10), repeat=4):
            l2, r2, l3, r3 = zip(xs[:4], heights)
            r1, l4 = (0, 0), (xs[4], 0)
            if min(det(r1, l3, l2), det(r1, l3, r2),
                   det(r2, l4, l3), det(r2, l4, r3)) <= 0:
                continue
            for y4 in (-2, 2):
                partial = [(r1,)]
                for l, r in ((l2, r2), (l3, r3), (l4, (xs[5], y4))):
                    extended = []
                    for path in partial:
                        val = det(path[-1], l, r)
                        ties += val == 0
                        for pt in ((l,) if val > 0 else (r,) if val < 0 else (l, r)):
                            if len(path) > 1:
                                assert det(path[-2], path[-1], pt) < 0
                            extended.append(path+(pt,))
                    partial = extended
                count += len(partial)
    assert count and ties
    print('Selected chains and equal-slope branches:', count, ties)


def constants():
    c = F(19, 20)
    assert (16*c+1)/18 == F(9, 10)
    assert 17*(90+3/c+15) < 1850 and 20*(90+3/c+15) < 2200
    r0, r1 = F('0.74088393'), F('0.74088394')
    y, z = r0**3/(1+r0**3), (1-r1)**3/(1+r1**3)
    assert y > F('0.289') and z > F('0.012')
    assert F('0.289')/F('0.9') > F('0.566')**2
    assert F('0.012')/F('0.1') > F('0.346')**2
    assert F('0.289')+(F('0.566')+F('0.346'))**2 > F('1.1')


if __name__ == '__main__':
    words()
    bridges()
    chains()
    constants()
