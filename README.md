# PowerMajorization: Exact Characterization and Convexity of Multiple-Copy Majorization Sets in Lean 4

[![Lean 4 CI](https://github.com/Changjian-Zeng/power-majorization-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Changjian-Zeng/power-majorization-lean4/actions/workflows/lean_ci.yml)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)
![Axioms: Standard 3](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)
![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)

**[Read Paper 1 (PDF)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/blob/main/papers/Paper1.pdf)** · [Series overview](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/blob/main/papers/Overview.pdf) · [All four papers and their proofs](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/tree/main/papers)

**Preprint DOI** · [10.5281/zenodo.25693226](https://doi.org/10.5281/zenodo.25693226) · **Software DOI** · [10.5281/zenodo.25693197](https://doi.org/10.5281/zenodo.25693197)

A standalone, zero-`sorry`, pure-Mathlib Lean 4 formalization establishing:

1. **Exact Large-Sample Blackwell Dominance for Finite Classical Binary Experiments** (including non-generic endpoints, zero coordinates, arbitrary irrational log-likelihood-ratio steps, and unequal supports);
2. **Exact Characterization of Fixed-Dimension Multiple-Copy Majorization Sets**
   $$M_d(y) := \{ x \in \Delta_d : \exists n \ge 1,\ x^{\otimes n} \prec y^{\otimes n} \}$$
   without taking closures and allowing zero coordinates;
3. **Convexity of $M_d(y)$** for every dimension $d \ge 1$ and every fixed probability vector $y \in \Delta_d$, directly addressing the characterization and convexity problems raised in Aubrun and Nechita (*Commun. Math. Phys.* 278, 2008; *Ann. Inst. H. Poincaré Probab. Stat.* 45, 2009, `arXiv:0707.0211` §4, pp. 11–12).

## Main Formalized Theorems

All results depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

| Theorem | Lean Identifier | Module | Summary |
| :--- | :--- | :--- | :--- |
| **Doubly Stochastic $\iff$ Partial Sums** | `PowerMajorization.matrix_partial_sums` | `PowerMajorization/Results.lean` | Equivalence between doubly stochastic matrix transport and descending partial-sum majorization. |
| **Large-Sample Binary Experiment Order** | `PowerMajorization.binary_equivalences` / `discrete_criterion` | `Results.lean`, `Endpoints.lean` | For any finite classical binary experiments $Y, X$, $(\exists n \ge 1,\ Y^n \to X^n) \iff (\forall^\infty n,\ Y^n \to X^n) \iff$ continuous moment/entropy conditions + finite additive-semigroup left/right endpoint tests. |
| **Exact Membership in $M_d(y)$** | `PowerMajorization.fixed_dimension_test` | `PowerMajorization/Endpoints.lean` | Power-free necessary and sufficient criterion for $x \in M_d(y)$ for any $d \ge 1$ and $x, y \in \Delta_d$ (covering permutations, zero coordinates, and coincident extremes). |
| **Convexity of $M_d(y)$** | `PowerMajorization.convex_power_set` | `PowerMajorization/Results.lean` | `Convex ℝ (PowerMajorizationSet d y)` for every fixed $y \in \Delta_d$, established via a label-preserving mixture lemma across distinct initial powers. |
| **Unified Summary & Closure Comparison** | `PowerMajorization.exact_power_set` / `closure_positive_powers` | `PowerMajorization/Results.lean` | Joint package of exact membership, eventual equivalence, convexity of $M_d(y)$, and closure characterization $\overline{M_d(y)}$. |

## Explicit Scope Boundaries

- Convexity is proved for the union set $M_d(y) = \bigcup_{n \ge 1} \{x : x^{\otimes n} \prec y^{\otimes n}\}$ at fixed $y$; we do not claim convexity of individual fixed-$n$ reachable sets.
- The characterization involves inequalities over real parameters $s \in \mathbb{R}$; no terminating decision algorithm for arbitrary real inputs is claimed.
- This repository addresses the exact membership and convexity questions for $M_d(y)$ and does not claim resolution of the separate dimension-dependent closure monotonicity question in `arXiv:0707.0211`.

## Quick Verification

Requires Lean 4 (`elan`) and `lake`. The pinned toolchain is `leanprover/lean4:v4.36.0` (47 Lean modules, pure Mathlib dependency):

```bash
lake exe cache get
lake build
```

To print the axiom dependencies of all declarations in the package:

```bash
lake env lean PowerMajorization/Audit.lean
```

## License

The Lean code is licensed under the [Apache License, Version 2.0](LICENSE). The linked manuscripts and overview are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
