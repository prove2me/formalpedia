-- Prove2me | Theorems.hex_f3.hex_d7.Thm_GeneralQPA_lemma_S4_8
-- name    : GeneralQPA.lemma_S4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:47.221375+00:00
-- url     : https://prove2.me/theorems/f3d7c68a-1b05-5aa8-8c43-1222aff67262
-- title:
--   Lemma S4.8 — geometric expansion of $1/(\Delta+c)$ for $\Delta\ge n\epsilon$
-- statement:
--   Fix $\epsilon>0$, $\eta\in\mathbb Z_{\ge0}$ and $c\in\mathbb R$. For all sufficiently large $n$ and every integer $\Delta\ge n\epsilon$,
--
--   $$\frac1{\Delta+c}=\sum_{i=0}^{\eta}\frac{(-c)^i}{\Delta^{i+1}}+O^{(n)}_{\epsilon,c,\eta}\big(n^{-(\eta+2)}\big),$$
--
--   the constant depending only on $\epsilon,c,\eta$ and the bound uniform in $\Delta$. It is the elementary expansion behind Theorem S4.9.
--
--   Differences from the source:
--   - encoding: 'for all sufficiently large n' → ∃ N ≥ 1 and K with the bound for every n ≥ N and every ∆ ∈ ℕ with ∆ ≥ nϵ; reason: Section S1 A
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.8, p. 23 (PDF 39)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.8 (Uniform expansion of shifted gap denominators), PDF 39. For fixed `ϵ > 0`,
`η ∈ ℤ_{≥0}`, `c ∈ ℝ`: for all sufficiently large `n` and all `∆ ∈ ℕ` with `∆ ≥ nϵ`,
`1/(∆ + c) = Σ_{i=0}^{η} (−c)^i/∆^{i+1} + O^{(n)}_{ϵ,c,η}(n^{−(η+2)})` (Eq. (S120)). -/
theorem lemma_S4_8 (ϵ : ℝ) (hϵ : 0 < ϵ) (η : ℕ) (c : ℝ) :
    ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ Δ : ℕ, (n : ℝ) * ϵ ≤ Δ →
      |1 / ((Δ : ℝ) + c) - ∑ i ∈ Finset.range (η + 1), (-c) ^ i / (Δ : ℝ) ^ (i + 1)| ≤
        K / (n : ℝ) ^ (η + 2) := by sorry

end GeneralQPA
