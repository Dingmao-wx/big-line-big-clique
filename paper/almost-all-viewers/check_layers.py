"""Exact constants and finite local tests for ray-layers.tex.

Run python -B check_layers.py. Set --device cpu only for a small CPU test.
Use integers for the local search. No asymptotic argument is checked here.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
import os


def arithmetic():
    a, b, c = F('0.95'), F('1.40'), F('2.05')
    r_min = F('0.49')
    assert r_min < F(1, 2)
    assert F('0.658')**3 < F(2, 7) < F('0.659')**3
    assert F('0.741') < F('0.76')
    assert F('0.76')**-2 == F(625, 361)
    for R, capacity in [(F('0.76'), 1), (F('0.675'), 2)]:
        assert R >= F(1, 2)
        assert a/R > 1 and 1/r_min < c and 1/a < 1/R
        assert (1-a)/R**2 > capacity*(1-a)
        if capacity == 2:
            assert a/R > b
            assert max(b, c/b) < 1/R and c < 1/R**2
        assert (1-a)*(1/R**2-capacity) > F('0.009')
        assert (1-a)/R**2 < 1
        r_max = F('0.741') if capacity == 1 else F('0.659')
        assert min(F(1, 2)-r_min, R-r_max)-F(1, 4000) > F('0.0095')
    assert F('0.0095')**2/9 > F(1, 100000)
    assert 8+63*(1+F(1, 42)) <= 80
    assert 80*42*5 <= 20000
    assert c**2 < F('4.21') and 9*F('4.21') < 38
    cost = F('0.1')+200*6*38+100*5*F('4.21')*200000
    assert cost < 430000000 and cost+200000 < 500000000
    assert F('0.009')*F('0.08')/9/500000000 == F('1.6e-13') > F('1e-13')
    assert 1-F('0.08653216') > F('0.9134')
    lo, hi = F('0.65863375'), F('0.65863376')
    assert lo**3 < F(2, 7) < hi**3
    z_upper = (1-lo)**3/(1+lo**3)
    for M, pct in enumerate((8010, 6408, 4490, 2716, 1226), 5):
        s = 1-F(pct, 10000)
        assert F(2, 9)*s*(2-s)+z_upper*(1-s)**2 < 2*s/(M-1)
    print("All rational endpoint and scale comparisons passed.")


def local_check(device, largest):
    # Place three consecutive changing rays L,H,R in final angular order.
    # There may be an old D between L,H and/or H,R. Old cells without
    # changes can be omitted since they do not affect the two boundaries.
    # Each exponents tuple gives the numbers already present in the six
    # final gaps, immediately before H changes. The four central gaps
    # in order are b,[c],d,[e] with absent gaps forced to zero.
    import torch
    if device == 'cuda':
        print(torch.cuda.get_device_name())
    for r in range(1, largest+1):
        base = r+1
        codes = torch.arange(16*base**6, dtype=torch.int32, device=device)
        fields = []
        for _ in range(6):
            fields.append(codes % base)
            codes = codes // base
        a, b, c, d, e, f = fields
        left_sep, right_sep = (codes & 1) != 0, (codes & 2) != 0
        left_late, right_late = (codes & 4) != 0, (codes & 8) != 0
        valid = (left_sep | (c == 0)) & (right_sep | (e == 0))
        # Scan the following word, resetting the run whenever it meets D.
        # D S^a L S^b [D S^c] H S^d [D S^e] R S^f D
        run = torch.where(left_late, a+1, 0)+b
        valid &= run <= r
        run = torch.where(left_sep, c, run)+1+d
        valid &= run <= r
        run = torch.where(right_sep, e, run)
        run = torch.where(right_late, run+1, 0)+f
        valid &= run <= r
        # All late singles between L and R lie above H's threshold.
        # Any r+3 of them would already make a visible island possible.
        available = (2+left_sep.int()+right_sep.int())*r-(b+c+d+e)
        valid &= available < r+3
        forbidden = ((left_late & right_late) |
                     (right_late & (f > 0)) | (left_late & (a > 0)))
        kept, wrong = torch.stack((valid.sum(), (valid & forbidden).sum())).tolist()
        assert kept > 0 and wrong == 0, (r, kept, wrong)
        print(f'M={r+3}: {16*base**6:,} codes; {kept:,} retained; {wrong} violations.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--device', choices=('cuda', 'cpu'), default='cuda')
    parser.add_argument('--max-r', type=int, default=7, choices=range(1, 8))
    args = parser.parse_args()
    build = Path(__file__).resolve().parent / 'build'
    build.mkdir(exist_ok=True)
    for key in ('TEMP', 'TMP', 'TMPDIR', 'TORCH_HOME', 'CUDA_CACHE_PATH'):
        os.environ[key] = str(build)
    arithmetic()
    local_check(args.device, args.max_r)
