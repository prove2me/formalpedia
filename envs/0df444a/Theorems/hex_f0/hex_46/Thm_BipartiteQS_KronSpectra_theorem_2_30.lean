-- Prove2me | Theorems.hex_f0.hex_46.Thm_BipartiteQS_KronSpectra_theorem_2_30
-- name    : BipartiteQS.KronSpectra.theorem_2_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:23:19.775397+00:00
-- url     : https://prove2.me/theorems/f0468eb0-e55a-5949-9c8c-199bf0ab1b43
-- title:
--   Theorem 2.30 — the set $\mathrm{CLS}$ of admissible spectral triples is a convex polytope
-- statement:
--   For every $m,n$, the set $\mathrm{CLS}\subseteq\mathbb R^m\times\mathbb R^n\times\mathbb R^{mn}$ of admissible spectral triples $(\operatorname{Spec}\rho_A,\operatorname{Spec}\rho_B,\operatorname{Spec}\rho_{AB})$ of density operators $\rho_{AB}$ on $\mathbb C^m\otimes\mathbb C^n$ is a convex polytope: it is the convex hull of a finite set of points.
--
--   Differences from the source:
--   - encoding: CLS ⊂ ℝ^{m+n+mn} is a convex polytope → for every m, n there is a finite set V ⊂ ℝ^m × ℝ^n × ℝ^{mn} with CLS = convexHull ℝ V; reason: a convex polytope is the convex hull of finitely many points (the thesis's own argument exhibits CLS as the convex hull of the finitely many generators (µ̄_i, ν̄_i, λ̄_i), p. 72); for m = 0 or n = 0, CLS = ∅ = convexHull ∅; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.30, p. 72

import Mathlib
import Definitions.hex_61.hex_02.Def_BipartiteQS_KronSpectra_Basic

namespace BipartiteQS.KronSpectra

/-- Theorem 2.30, p. 72: for every `m, n`, the set `CLS ⊆ ℝ^m × ℝ^n × ℝ^{mn}` of admissible
spectral triples of `ℂ^m ⊗ ℂ^n` is a convex polytope: the convex hull of finitely many points. -/
theorem theorem_2_30 (m n : ℕ) :
    ∃ V : Finset (SpecTriple m n), CLS m n = convexHull ℝ (V : Set (SpecTriple m n)) := by sorry

end BipartiteQS.KronSpectra
