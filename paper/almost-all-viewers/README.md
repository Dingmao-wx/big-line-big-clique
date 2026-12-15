# Visible islands for almost every point

**Research manuscripts · 从一个外点到几乎每个外点**

[中文成果导读](RESULTS.zh-CN.md) · [Sharp endpoint, 20 pages](endpoint.pdf) · [Qualitative theorem, 19 pages](all-sizes.pdf) · [Collected papers, 210 pages](viewer-proofs.pdf)

For a finite planar point set $P$, an island is a nonempty set $D=P\cap\operatorname{conv}(D)$. An observer $p\in P\setminus D$ sees the island if every open segment from $p$ to a point of $D$ avoids $P$. Let $\nu_M(p;P)$ count the maximum number of pairwise disjoint $M$-point islands that $p$ sees.

The [qualitative manuscript](all-sizes.pdf) gives the following result without assuming the general structural assertions W or H. Fix $b\ge 4$ and $M\ge 1$. Among $n$-point sets with no $b$ collinear points, for every positive integer threshold $t(n)=o(n)$,

$$
\max_P \frac{1}{n}\bigl|\{p\in P:\nu_M(p;P)<t(n)\}\bigr|\longrightarrow 0.
$$

Each observer can choose a different family of islands. Equivalently, for any fixed $0<\varepsilon<1$, at least $(1-\varepsilon)n$ points each see at least $c(b,M,\varepsilon)n$ disjoint islands for all sufficiently large $n$. The constant may depend on the exceptional proportion.

## Sharp coefficient and exceptional observers

The [endpoint manuscript](endpoint.pdf) uses the designated-triples theorem H on page 1 of [Thrubwell's preprint](https://hexagonmath.org/pdf/2612.01655v1) to obtain the largest coefficient for which only $o(n)$ observers fall below the threshold, uniformly over $P$. For fixed $b$ and $M$ it gives

$$
c_{b,M}=\frac{1}{D_M}, \qquad D_M=\left\lfloor\frac{(M+2)^2}{4}\right\rfloor.
$$

Under H the endpoint is attained. Almost every observer sees at least $\lceil n/D_M\rceil$ disjoint islands. The construction ruling out a larger coefficient has no four collinear points and does not use H. For fixed $M$, the limiting worst-case fraction below $(1+\varepsilon)n/D_M$ is of order $\varepsilon$ as $\varepsilon$ decreases to zero.

Sections 2–4 define a computable error $E_b(n)$. At most $64M\sqrt{E_b(n)}\,n$ observers miss the endpoint for **at least one** size $1\le m\le M$. H gives $E_b(n)\to0$, allowing $M$ to grow subject to $M\sqrt{E_b(n)}\to0$. The finite tests are expensive and currently give no practical general threshold. Section 11 gives elementary bounds when most points lie on one geometrically irreducible cubic.

## Reading guide

| Question | Where to look |
| --- | --- |
| How does the argument pass from one observer to almost every observer? | [All sizes](all-sizes.pdf), §§1–12. Page 19 lists the supporting arguments. |
| What happens if an observer can exclude a small set of vertices? | [All sizes](all-sizes.pdf), §13, also covering cliques through a prescribed point and empty pentagons. |
| Where are the sharp bounds proved? | [Endpoint](endpoint.pdf), §§1, 5–8, 10. This sharpens the comparison in [Quantitative bounds](almost-all-viewers.pdf), §§5–7 and [paired convex chains](paired-arcs.pdf), §§8–9. |
| What if the five vertices must be in strictly convex position? | [Endpoint](endpoint.pdf), §9 gives a linear packing of visible empty pentagons using H and [Barát et al.](https://arxiv.org/pdf/1207.3633). |
| Why can there be exceptional observers? | [Quantitative bounds](almost-all-viewers.pdf), §16 gives arbitrarily large examples in which one point sees no three-point island. |

The papers extend the question in [Scott D. Kominers, Theorem 2](https://hexagonmath.org/pdf/2612.01532v1#page=1). Sections 2–4 of the qualitative manuscript present the ordered-triples argument from §3 of [Nempnett Thrubwell, *Collinear triples, cubic curves and visibility Ramsey*](https://hexagonmath.org/2612.01655v1), translated and adapted to this setting. Later sections adapt the stationary, rigidity and arithmetic arguments from the same work, published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The qualitative argument avoids assuming the general assertions W and H defined in the quantitative manuscript.

The Lean development at the repository root covers the Big-Line–Big-Clique theorem. The almost-every-observer statement appears here as a written mathematical argument. The seven `check_*.py` scripts test finite examples and numerical inequalities. The PyTorch scripts `check_endpoint.py`, `check_layers.py` and `check_sparse_pairs.py` default to CUDA. Run `python -B check_endpoint.py` to check the allocation, scale and construction estimates in the latest manuscript. These checks do not run real quantifier elimination or verify H.

## Files and reproduction

The collection includes thirteen individual PDFs and corresponding TeX sources, primarily in Chinese. Earlier notes describe the scope of their own arguments. Start with [all-sizes.tex](all-sizes.tex) for the qualitative result and [endpoint.tex](endpoint.tex) for the sharp coefficient. Use XeLaTeX with CTeX and Fandol for the Chinese sources, and pdfLaTeX for [rank-product.tex](rank-product.tex). Run the appropriate TeX engine twice to resolve references.

To assemble the collection from the included PDFs, run the following in this directory with TeX Live and PyMuPDF installed. The navigation checks were tested with PyMuPDF 1.27.2.2.

```sh
python -c "from pathlib import Path; Path('build').mkdir(exist_ok=True)"
xelatex -no-shell-escape -halt-on-error -output-directory=build tools/reader-index.tex
python -B tools/assemble_reader.py
```

The assembled file is written to `build/viewer-proofs.pdf`. The first two pages link to the main results and all thirteen papers. The chapter and section bookmarks use the collection's page numbers. Printed page numbers are local to each paper.
