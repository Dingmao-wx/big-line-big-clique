"""Rational certificates for the thresholds in Theorems 5 through 8.
Run python -B check_proportions.py. Only checks numerical inequalities.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product

src = Path(__file__).with_name('almost-all-viewers.tex').read_text(encoding='utf-8-sig')


def bracket(x, d):
    lo, hi = F(0), max(F(1), x)
    for _ in range(60):
        mid = (lo+hi)/2
        if mid**d <= x:
            lo = mid
        else:
            hi = mid
    assert lo**d <= x <= hi**d
    return lo, hi


def check(M, dim, cutoff, error=F(0)):
    a = F(2, 2**(dim+1)+1)
    y = F(29, 100) if (M,dim)==(4,2) else a
    low1, hi1 = bracket(1-y,dim+1)
    low2, hi2 = bracket(y,dim+1)
    z0, z1 = (low1-hi2)**(dim+1), (hi1-low2)**(dim+1)
    assert 0 < z0 <= z1 <= a <= y
    for left, middle, right in product((0,1), repeat=3):
        def cost(i,j):
            return [z0,y,a][i+j]
        full = cost(left,right)
        if left+right == 1 and middle == 0:
            # y + (root(y) + root(z))^(dim+1) = 1 by definition of z.
            assert full==y and sorted([cost(left,middle),cost(middle,right)])==[z0,y]
            continue
        if left+right:
            # root(c1) + root(c2) >= 2*root(min(c1,c2)).
            assert full + 2**(dim+1)*min(cost(left,middle), cost(middle,right)) >= left+right
    def gap(x, z):
        return 2*x/(M-1) - a*x*x - 2*y*x*(1-x) - z*(1-x)**2 - error
    assert gap(cutoff,z1)>0 and gap(F(0),z1)<0
    assert 2*y-a-z1 > 0  # gap is convex, hence positive beyond cutoff
    if not error:
        assert gap(cutoff-F(1,1000000 if dim==1 else 1000),z0) < 0
    print(f'M={M}, dimension={dim}: exception fraction < {cutoff} (strict)')


for M, upper in [(4,383417),(5,754052)]:
    check(M,1,F(upper,10**6))
for M, upper in [(4,F(2,5)),(5,F(4,5))]:
    check(M,1,upper,F(5,2000))
row = [87,199,360,551,729,878]
for M, upper in enumerate(row,4):
    check(M,2,F(upper,1000))
for vals in (row,[1000-v for v in row]):
    assert '&'.join(f'0.{v:03d}' for v in vals) in src
assert r'29/100 & M=4' in src and r'2/9 & M\ge5' in src
assert r'a_2,y_2,z_2' in src
print('Checked printed rows, signs, and all binary label patterns.')


def check_long_lines(h, profile, R, T, row):
    """h=None denotes the constant half profile on paths of any length."""
    m = min(min(r, 1-r) for r in profile)
    if h is not None:
        assert len(profile) == h-1
        assert T >= sum(F(min(d, h-d+1), d**3) for d in range(3, h+1))
    else:
        assert profile == [F(1, 2)]*2
        # Sum to 1000 and bound the remaining tail by the integral from 1000.
        assert T >= sum(F(1, d*d) for d in range(3, 1001)) + F(1, 1000)
    assert all((1-left)**3 + right**3 <= R
               for left, right in zip([1]+profile, profile+[0]))
    printed = '&'.join(f'0.{v:03d}' for v in row)
    assert src.count(printed) >= 2
    for M, lower in enumerate(row, 4):
        k = M-2
        assert k*R < 1
        c = (2-2*k*R)/(1+T+R)
        D = R*(2*k+c)
        assert D == 2-c*(1+T)
        left0, left1 = bracket(R*(k+c-1), 3)
        right0, right1 = bracket(D, 3)
        z0 = (max(0, left0-m*right1)/(1-m))**3
        z1 = (max(0, left1-m*right0)/(1-m))**3
        assert 0 <= z0 <= z1 < D
        for u, v, w in product((0, 1), repeat=3):
            if u+w == 2:
                assert D == R*(2*k+c) and u+v and v+w
            elif u+w == 1:
                assert (u+v or v+w) and D >= R*(k+c-1)
            else:
                assert -z0-c*T <= 0
        lo, hi = F(lower, 1000), F(lower+1, 1000)
        assert c-2*lo+(D-z1)*lo**2 > 0
        assert c-2*hi+(D-z0)*hi**2 < 0
        print(f'h={h or "any"}, M={M}: smaller root in ({lo}, {hi})')


check_long_lines(None, [F(1, 2)]*2, F(1, 4), F(395, 1000), [382, 173])
check_long_lines(3, [F(63, 113), F(50, 113)], F(63, 113)**3, F(1, 27),
                 [747, 542, 315, 121])
check_long_lines(4, [F(7, 12), F(1, 2), F(5, 12)], F(7, 12)**3,
                 F(2, 27)+F(1, 64), [633, 403, 183, 5])


def f(r):
    return (1-r)**2*(1+r**(-2))


def difference(r):
    return f(r)-3*(2*r*r-1)/(1+r*r)


def stationary_exception(r):
    return f(r)/(2+f(r))


rl, rh = F('0.74088393'), F('0.74088394')
assert difference(rl) > 0 > difference(rh)
assert F(2, 9) < rl**3/(1+rl**3) < rh**3/(1+rh**3) < F(1, 2)
assert F('0.08653214') < stationary_exception(rh)
assert stationary_exception(rl) < F('0.08653216') == 1-F('0.91346784')
assert all(v in src for v in ('0.74088393', '0.74088394', '0.08653214',
                              '0.08653216', '0.91346784'))
a = F(2, 9)
rl, rh = F('0.658'), F('0.659')
assert rl**3 < a/(1-a) < rh**3
assert F(1, 8) < f(rh) < f(rl) < F(2, 5)
z_min = (bracket(1-a, 3)[0]-bracket(a, 3)[1])**3
alpha = F(1, 6)
assert a*(2*alpha-alpha*alpha)+z_min*(1-alpha)**2 > alpha/2
print('Checked the four-point optimum and the nonnegativity bounds for M=5,...,9.')
