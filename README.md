# The biclique partition deficit of sparse random graphs

Zenodo: [doi:10.5281/zenodo.24714324](https://doi.org/10.5281/zenodo.24714324) (all versions).

**Author:** Yitzchak Shmalo (Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering, The Hebrew University of Jerusalem)

## Overview

For every edge-probability sequence $p = p(n) \to 0$ with $np \to \infty$, this paper proves that the biclique partition number $\tau(G(n,p))$ satisfies
$$n - \tau(G(n, p)) = (1 + o(1)) \frac{2\log(np)}{p}$$
in probability, resolving the sparse asymptotic conjectured by Chung and Peng uniformly across the entire vanishing-density regime with diverging average degree.
The proof retains the $q^4$ two-vertex binomial tail after star removal to obtain an explicit finite tail bound valid whenever $p \le 1/5$ and $np \ge e^{40}$, and also establishes the sharp deterministic inequality $0 \le n - \alpha(G) - \tau(G) \le e_4(G)/4$.

## Repository contents

- `main.tex`, [`main.pdf`](main.pdf) — manuscript source and compiled PDF.
- `figures/` — vector PDF figures (`fig1_sparse_regime_coverage.pdf`, `fig2_two_vertex_tail_bound.pdf`, `fig3_exact_small_graphs_and_audit.pdf`).
- `scripts/` — exact-arithmetic verification scripts (`explore.py`, `independent_audit.py`) and saved execution outputs.
- `SHA256SUMS`, `LICENSE` — integrity hashes and licenses (CC BY 4.0 for text/figures; MIT for scripts).
