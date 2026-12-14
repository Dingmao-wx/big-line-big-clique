"""Finite identities used in sparse-pairs.tex, including simultaneous crossings.

Run with python -B check_sparse_pairs.py.  This does not test the limit argument.
The sorting keys, tile centers and segment increments are all integer-valued.
"""
import os
from pathlib import Path

build = Path(__file__).resolve().parent / "build"
build.mkdir(exist_ok=True)
for key in ("TEMP", "TMP", "TMPDIR", "TORCH_HOME", "CUDA_CACHE_PATH"):
    os.environ[key] = str(build)

import torch


def check_arrangements(y):
    """Use X_i=i, storing v_i=(1,(i+1)/n) in the notation of the paper."""
    device = y.device
    batch, n = y.shape
    ids = torch.arange(n, device=device)
    # Each time is a signed rational with denominator at most n-1.
    # This common multiple is exact for n <= 16.
    assert 2 <= n <= 16
    common = 360360
    i, j = torch.triu_indices(n, n, 1, device=device)
    key = (y[:, j]-y[:, i])*(common//(j-i))
    # Within one reversed block the lexicographic order of i,j exchanges
    # adjacent labels. Check this below via agreement of the two centers.
    order = torch.argsort(key, dim=1, stable=True)
    events = order.shape[1]
    times = torch.full((batch, n, n), events, dtype=torch.long, device=device)
    positions = order.argsort(dim=1)
    times[:, i, j] = positions
    times[:, j, i] = positions
    path = times.argsort(dim=2)[:, :, :-1]
    assert (path != ids[None, :, None]).all()
    signs = torch.sign(ids[None, :, None]-path)
    v = torch.stack((torch.full_like(ids, n), ids+1), dim=1)
    d = v[path]*signs[..., None]
    # All coordinates in the remaining calculation are in units 1/(2n).
    origin = 2*(v.sum(dim=0)-v.cumsum(dim=0))+v
    z = origin[None, :, None, :] + 2*d.cumsum(dim=2)-d
    both = torch.empty((batch, n, n, 2), device=device, dtype=torch.long)
    both.scatter_(2, path[..., None].expand_as(z), z)
    assert torch.equal(both[:, i, j], both[:, j, i])
    assert (z >= 0).all() and (z <= 2*n*n).all()
    assert (origin[None] + 2*d.sum(dim=2) == 2*v.cumsum(dim=0)-v).all()
    det = d[..., 0]*v[None, :, None, 1]-d[..., 1]*n
    assert (det == n*(ids[None, :, None]-path).abs()).all()
    assert (det > 0).all()
    # Along each path, equal times in the original geometry must stay together.
    original = torch.zeros_like(times)
    original[:, i, j] = key
    original[:, j, i] = key
    on_line = original.gather(2, path)
    assert (on_line.diff(dim=2) >= 0).all()
    return int((on_line.diff(dim=2) == 0).any(dim=2).any(dim=1).sum())


def check_spans(device):
    length = 16
    indices = torch.arange(length, device=device)
    bits = torch.arange(2**length, device=device)[:, None]
    right = (bits >> indices) & 1
    pos = torch.where(right.bool(), indices, length).sort(dim=1).values
    for k in range(1, length+1):
        end, start = pos[:, k-1:], pos[:, :length-k+1]
        span = torch.where(end < length, end-start, 0)
        assert (span.sum(dim=1) <= (k-1)*(length-1)).all()
    print(f"Right-partner orders: {2**length} masks, all {length} window sizes.")


if __name__ == "__main__":
    device = torch.device("cuda")
    print(torch.cuda.get_device_name())
    torch.manual_seed(261201532)
    count = 0
    for _ in range(16):
        rows = torch.randint(-10, 11, (2048, 16), device=device)
        rows[0] = 0
        rows[1] = (torch.arange(16, device=device)-8)**3
        count += check_arrangements(rows)
    print(f"Arrangements: 32768, including {count} with concurrent triples.")
    check_spans(device)
