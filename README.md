# Big-Line–Big-Clique Conjecture

**The Big-Line–Big-Clique Conjecture of Kára, Pór and Wood is solved for all positive integers $k$ and $\ell$.** This repository contains the complete proof in Lean 4.

For every $k,\ell \ge 1$ there exists $N=N(k,\ell)$ such that every finite set $P$ of at least $N$ points in the real plane contains either

- $\ell$ collinear points, or
- $k$ pairwise visible points.

Two distinct points of $P$ are visible if their open segment contains no point of $P$. Visibility is tested against the entire set, including points outside the chosen clique.

## Read the proof

Yincheng Li and Taole Sun, [*The big-line-big-clique conjecture for finite planar point sets*](paper/main.pdf) (PDF, 20 pages).

[Main.lean](BLBC/Main.lean) proves `BLBC.big_line_big_clique` and gives the full statement with the project definitions expanded. [Plain.lean](Plain.lean) states the result using only Mathlib, with exact witness sizes and closed segments. [Exact.lean](Exact.lean) derives this formulation from the main theorem.

## Verify locally

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins Lean 4.19.0 and a specific Mathlib revision.

```sh
lake update
lake exe cache get
lake build BLBC Plain Exact
lake env lean -DwarningAsError=true Audit.lean
lake env lean -j1 -s65536 -DwarningAsError=true Replay.lean
```

The [axiom audit](logs/build.txt) reports only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](logs/replay.txt) rechecks the three theorem statements and their dependencies in an empty Lean kernel environment. Look for `AUDIT_PASS`, `REPLAY_PASS` and `NEGATIVE_CONTROL_PASS`. The last check confirms that the kernel rejects a deliberately incorrect proof term.
