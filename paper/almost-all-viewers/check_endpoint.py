"""Finite checks for endpoint.tex. Run python -B check_endpoint.py.
The CUDA tests exercise lemmas, not real quantifier elimination or the limit H.
"""
from pathlib import Path
import os

build = Path(__file__).resolve().parent / 'build'
build.mkdir(exist_ok=True)
for key in ('TEMP', 'TMP', 'TMPDIR', 'TORCH_HOME', 'CUDA_CACHE_PATH', 'XDG_CACHE_HOME'):
    os.environ[key] = str(build)
os.environ['OMP_NUM_THREADS'] = '1'
import torch

def constants():
    for b in (4, 5, 32, 1000):
        for q in (2, 4, 101, 10**6):
            r = q*b**3
            C = 2*r*(8*r)**3
            a = (1 << 22)*C
            inv_lambda = 100*1024**2*C**2*a**2
            m = a**4
            assert m >= 16**4*inv_lambda
            assert 3*(b-1)*80*C*m < a**7
    # Both ratios decrease for w >= 32 by the ratio of consecutive terms.
    assert 32**24 <= 2**(5*32)
    assert 33**24 < 32**24*2**5 and 33**2 < 2*32**2
    print('Exact finite-scale and logarithm constants passed.')

def allocations(device):
    total = 0
    for m in range(1, 9):
        D = (m+2)**2//4
        for d in range(6):
            idx = torch.arange(m**(d+1), device=device, dtype=torch.int64)
            s = torch.stack([(idx//m**k) % m for k in range(d+1)], -1)
            rem = s.sum(1, keepdim=True)
            cost = (m - s).sort(-1).values.cumsum(-1)
            R = torch.arange((d+3)*m+1, device=device)[None, :]
            # Count the blocks actually constructed, including the final tail.
            h = torch.searchsorted(cost, R.expand(len(idx), -1).contiguous(), right=True)
            packed = h + torch.clamp_min(R-cost[:, -1:], 0)//m
            slack = D*packed+D-2+D*torch.clamp_min(d-R, 0)-d-R-rem
            assert int(slack.min()) >= 0, (d, m)
            total += slack.numel()
    m = torch.arange(1, 1000001, device=device)
    g = (m-1)//2
    D = (m+2)**2//4
    assert bool(((D == (g+2)*(m-g)) & (D >= 2*m) & (4*m*(528*m+1) <= 4096*m*m)).all())
    print(f'{total:,} quota cases passed, plus 1,000,000 size identities.')

def scales(device):
    # In each substring of length ell, min(2h,ell) centers have a <= h.
    ell = torch.arange(1,4097, device=device)[None,:]
    T = ell.T
    counts = torch.zeros((4096,4096), device=device, dtype=torch.int32)
    for j in range(13):
        h = 2**j
        counts += (h <= T) * torch.clamp_max(ell, 2*h)
    rhs = ell*(4+torch.log2(T.double()/ell))
    assert not bool(((counts > rhs) & (ell <= T)).any())
    print('All 8,390,656 pairs of substring and string lengths through 4096 passed.')

def rounding(device):
    # Test Section 10 including arbitrary n through a finite grid of epsilons.
    m = torch.arange(1,129, device=device)[:,None,None]
    r = torch.arange(2,129, device=device)[None,:,None]  # epsilon=1/r
    offsets = torch.arange(61, device=device)[None,None,:]
    D = (m+2)**2//4
    c = (m-1)//2+2
    n = 8*D*(c+4)*r + offsets
    k = (2*n*r)//(2*c*r+1)
    l = k//(4*r)
    h = n-c*k-2*l+1
    nu = (k+2*l-2)//(m+2-c)+h
    good = ((l >= 2) & (h >= 1) & (h < c+4) &
            (D*nu*r < (r+1)*n) & (l*8*(c+1)*r >= n))
    assert bool(good.all())
    print(f'{good.numel():,} padded configurations passed the threshold comparison.')
    # Section 11: exact coefficient comparisons, including the two endpoints.
    assert 132*523+63 == 69099 and 132*9+1 == 1189
    assert 8*1500 >= 18*(8*66+127) and 8*25 >= 18*(8+3)
    assert 127+132*3 == 523 and 3+2*3 == 9
    assert bool(torch.where(m >= 4, 4*D >= 9*m, D == 2*m).all())
    print('Near-cubic constants passed.')

def cubic(device):
    # For w(t)=(t,t^3), the third chord parameter is -t-u.
    x = torch.arange(-1000, 1001, device=device)
    a, b = x[:,None], x[None,:]
    c = -a-b
    far = (c != b) & ((c-a)*(b-a) > 0)
    same_arc = (a*b > 0) & (a != b)
    assert not bool((same_arc & far & far.T).any())
    assert int(same_arc.sum()) == 2*1000*999
    # Actual integer sites for the three groups in Section 10.
    # Dual line of w(t): y = t X + t^3.  For parameters a,b the
    # intersection is X=-(a^2+ab+b^2), Y=-ab(a+b).
    k, l = 320, 128
    den = 40*(k+l)
    u = torch.arange(l, device=device)-8*den//5
    w = torch.arange(k, device=device)+den
    v = (-u[:,None]-w[None,:]).unique(sorted=True)
    assert len(v) == k+l-1 and u[-1] < v[0] and v[-1] < w[0]
    a, b = u[:,None], w[None,:]
    X, Y = -(a*a+a*b+b*b), -a*b*(a+b)
    # Compare counts for each line in chunks, without floating point.
    def below(ts):
        ans = torch.zeros_like(X)
        for ts1 in ts.split(48):
            t = ts1[:,None,None]
            ans += (1+(Y-X*t-t**3).sign()).sum(0)
        return ans
    U,V,W = (below(t) for t in (u,v,w))
    e1,e2 = U-W,-V-W
    n = len(u)+len(v)+len(w)
    assert torch.unique((e1+2*n)*(4*n+1)+e2).numel() == k*l
    for field, ids in ((e2,a.expand_as(X)), (e1,-a-b), (e1-e2,b.expand_as(X))):
        order = (ids*10**11+X).flatten().argsort()
        t = ids.flatten()[order]
        select = t[1:] == t[:-1]
        assert bool((field.flatten()[order].diff()[select] > 0).all())
        length = (e1.flatten()[order].diff().abs()+e2.flatten()[order].diff().abs())*select
        lens = torch.zeros(int(t.max()-t.min())+1, dtype=torch.int64, device=device)
        lens.scatter_add_(0, t[1:]-t.min(), length)
        assert int(lens.max()) <= 4*n
    print(f'Chord direction checks passed for 1,998,000 ordered pairs. '
          f'Injection, label order and length passed for {k*l:,} sites.')

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--device', choices=('cuda','cpu'), default='cuda')
    device = parser.parse_args().device
    torch.set_num_threads(1)
    print(torch.cuda.get_device_name(0) if device == 'cuda' else 'CPU')
    constants()
    allocations(device)
    scales(device)
    rounding(device)
    cubic(device)
