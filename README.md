# Big-Line–Big-Clique Conjecture

**The Big-Line–Big-Clique Conjecture of Kára, Pór and Wood is solved for all positive integers $k$ and $\ell$.** This repository contains the complete proof in Lean 4.

For every $k,\ell \ge 1$ there exists $N=N(k,\ell)$ such that every finite set $P$ of at least $N$ points in the real plane contains either

- $\ell$ collinear points, or
- $k$ pairwise visible points.

Two distinct points of $P$ are visible if their open segment contains no point of $P$. Visibility is tested against the entire set, including points outside the chosen clique.

## Proof timeline

The first written proof for all positive integers $k$ and $\ell$ was complete by **12 December 2026 at 22:31:27 Beijing time** (China Standard Time, UTC+08:00), equivalent to **14:31:27 UTC**.

Local file records show that the manuscript source was created at **22:15:20** and the first PDF was generated at **22:20:23** that evening, both in Beijing time. The **22:31:27** timestamp comes from the earliest surviving complete draft, a 16-page PDF.

The [Lean 4 proof](https://github.com/Dingmao-wx/big-line-big-clique/commit/1c7cf551f06f5eda62973576c92e03d88423834e) and the [20-page manuscript](https://github.com/Dingmao-wx/big-line-big-clique/commit/54d389ea7b21de71b7a23bcc9cd949f116035497) were committed to this repository the following day, **13 December 2026**, Beijing time.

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
