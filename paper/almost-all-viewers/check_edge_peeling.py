"""Check the 13 strict proportion bounds in edge-peeling.tex with rational arithmetic."""
from fractions import Fraction as F

def cube_root_floor(value, denominator):
    lo, hi = 0, denominator + 1
    while hi - lo > 1:
        k = (hi + lo) // 2
        if k**3 * value.denominator <= value.numerator * denominator**3:
            lo = k
        else:
            hi = k
    return F(lo, denominator)

def weight_bound(y):
    grid = 10**8
    upper = cube_root_floor(1 - y, grid) + F(1, grid)
    lower = cube_root_floor(y, grid)
    assert upper**3 > 1 - y and lower**3 <= y
    return (upper - lower)**3

def verify_proportions():
    entries = [9671, 9134, 8581, 8010, 7282, 6408, 5453, 4490,
               3570, 2716, 1935, 1226, 583]
    weights = {4: F(36651, 100000), 5: F(28911, 100000), 6: F(23719, 100000)}
    margins = []
    for size, coeff in enumerate(entries, 4):
        y = weights.get(size, F(2, 9))
        z = weight_bound(y)
        g = F(coeff, 10000)
        a = 1 - g
        assert F(2, 9) <= y <= F(1, 2) and 0 < z < F(2, 9)
        margin = 4*a/(size+1) - (F(2, 9)*a*a + 2*y*a*g + z*g*g)
        assert margin > 0
        print(f'M={size:2}: good > {float(g):.4f}, certified slack > {margin.numerator*10**9//margin.denominator}e-9')
        margins.append(margin)
    print(f'{len(entries)} bounds passed, minimum slack > {int(min(margins)*10**9)}e-9.')

if __name__ == '__main__':
    verify_proportions()
