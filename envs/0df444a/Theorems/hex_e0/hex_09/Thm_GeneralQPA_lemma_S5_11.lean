-- Prove2me | Theorems.hex_e0.hex_09.Thm_GeneralQPA_lemma_S5_11
-- name    : GeneralQPA.lemma_S5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:43.029976+00:00
-- url     : https://prove2.me/theorems/e009f35c-b8f6-59ef-84db-abcc77a9e8f8
-- title:
--   Lemma S5.11 — ordered constraints are joined by unit steps keeping $s^{[\lambda]_g|y}(p)>0$
-- statement:
--   Let $[\lambda]_g\subset\mathbb Z^2$ be a generalized Young diagram, $p\in\mathbb R^d_{\ge0}$, and let $x,x'$ be constraints (lower and upper bounds $x_l,x_u$ on the entry of each box) with $x_l\le x'_l$ and $x_u\le x'_u$ entrywise and $s^{[\lambda]_g|x}(p),s^{[\lambda]_g|x'}(p)>0$, where $s^{[\lambda]_g|x}(p)=\sum_{\{w\}_g\vdash_d[\lambda]_g|x}p^{\#(\{w\}_g)}$. Then there are constraints $x=y_0,y_1,\dots,y_N=x'$ such that each step raises exactly one bound (lower or upper) of exactly one box by $1$, and $s^{[\lambda]_g|y_k}(p)>0$ for all $k$.
--
--   Differences from the source:
--   - encoding: symbols 1, …, d and constraint bounds in {1, …, d} → symbols Fin d (0-based) and ℤ-valued bounds restricted to {0, …, d − 1}; reason: a relabelling
--   - encoding: the sequence (y_k)_{0≤k≤N} → a function y : ℕ → constraints with y 0 = x, y N = x′; reason: the same data
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.11, p. 43 (PDF 59)

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.11 (Incremental constraint connections), PDF 59. For constraints `x ≤ x′` of a gYD
(entrywise, both bounds) with `s^{[λ]_g|x}(p), s^{[λ]_g|x′}(p) > 0` (`p ≥ 0`), there is a chain
`x = y_0, …, y_N = x′` in which each step raises one bound of one box by `1` (Eq. (S286)) and
`s^{[λ]_g|y_k}(p) > 0` for all `k` (Eq. (S287)). -/
theorem lemma_S5_11 {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ) (hx : IsConstraint d x) (hx' : IsConstraint d x')
    (hle : ConstraintLE x x') (hs : 0 < genSchur Λ x p) (hs' : 0 < genSchur Λ x' p) :
    ∃ (N : ℕ) (y : ℕ → Λ → ℤ × ℤ), y 0 = x ∧ y N = x' ∧
      (∀ j < N, ∃ b : Λ, (y (j + 1) = Function.update (y j) b ((y j b).1 + 1, (y j b).2)) ∨
          (y (j + 1) = Function.update (y j) b ((y j b).1, (y j b).2 + 1))) ∧
      ∀ j ≤ N, 0 < genSchur Λ (y j) p := by sorry

end GeneralQPA
