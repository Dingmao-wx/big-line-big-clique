# Visible islands for almost every point

**Research manuscripts · 从一个外点到几乎每个外点**

[Main argument, 19 pages](all-sizes.pdf) · [Quantitative bounds, 39 pages](almost-all-viewers.pdf) · [Collected papers with bookmarks, 189 pages](viewer-proofs.pdf)

For a finite planar point set $P$, an island is a nonempty set $D=P\cap\operatorname{conv}(D)$. An observer $p\in P\setminus D$ sees the island if every open segment from $p$ to a point of $D$ avoids $P$. Let $\nu_M(p;P)$ count the maximum number of pairwise disjoint $M$-point islands that $p$ sees.

The main manuscript gives a proof of the following statement. Fix $b\ge 4$ and $M\ge 1$. Among $n$-point sets with no $b$ collinear points, for every positive integer threshold $t(n)=o(n)$,

$$
\max_P \frac{1}{n}\bigl|\{p\in P:\nu_M(p;P)<t(n)\}\bigr|\longrightarrow 0.
$$

Each observer can choose a different family of islands. Equivalently, for any fixed $0<\varepsilon<1$, at least $(1-\varepsilon)n$ points each see at least $c(b,M,\varepsilon)n$ disjoint islands for all sufficiently large $n$. The constant may depend on the exceptional proportion.

## Reading guide

| Question | Where to look |
| --- | --- |
| How does the argument pass from one observer to almost every observer? | [All sizes](all-sizes.pdf), §§1–12. Page 19 lists the supporting arguments. |
| What happens if an observer can exclude a small set of vertices? | [All sizes](all-sizes.pdf), §13, also covering cliques through a prescribed point and empty pentagons. |
| How large can a coefficient independent of $\varepsilon$ be? | [Quantitative bounds](almost-all-viewers.pdf), §§5–7 and [paired convex chains](paired-arcs.pdf), §§8–9. The explicit lower bound uses the designated-triples theorem H. |
| Why can there be exceptional observers? | [Quantitative bounds](almost-all-viewers.pdf), §16 gives arbitrarily large examples in which one point sees no three-point island. |

The papers extend the question in [Scott D. Kominers, Theorem 2](https://hexagonmath.org/pdf/2612.01532v1#page=1). Sections 2–4 of the main manuscript present the ordered-triples argument from §3 of [Nempnett Thrubwell, *Collinear triples, cubic curves and visibility Ramsey*](https://hexagonmath.org/2612.01655v1), translated and adapted to this setting. Later sections adapt the stationary, rigidity and arithmetic arguments from the same work, published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The qualitative argument avoids assuming the general assertions W and H defined in the quantitative manuscript.

The Lean development at the repository root covers the Big-Line–Big-Clique theorem. The almost-every-observer statement appears here as a written mathematical argument. The six `check_*.py` scripts test finite examples and numerical inequalities. The two PyTorch scripts, `check_layers.py` and `check_sparse_pairs.py`, default to CUDA.

## Files and reproduction

The collection includes twelve individual PDFs and corresponding TeX sources, primarily in Chinese. Earlier notes describe the scope of their own arguments. Start with [all-sizes.tex](all-sizes.tex) for the combined argument. Use XeLaTeX with CTeX and Fandol for the Chinese sources, and pdfLaTeX for [rank-product.tex](rank-product.tex). Run the appropriate TeX engine twice to resolve references.

To assemble the collection from the included PDFs, run the following in this directory with TeX Live and PyMuPDF installed. The navigation checks were tested with PyMuPDF 1.27.2.2.

```sh
python -c "from pathlib import Path; Path('build').mkdir(exist_ok=True)"
xelatex -no-shell-escape -halt-on-error -output-directory=build tools/reader-index.tex
python -B tools/assemble_reader.py
```

The assembled file is written to `build/viewer-proofs.pdf`. The chapter and section bookmarks use the collection's page numbers. Printed page numbers are local to each paper.
