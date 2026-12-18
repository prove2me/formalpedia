-- Prove2me | Theorems.hex_de.hex_05.Thm_GeneralQPA_lemma_S4_25
-- name    : GeneralQPA.lemma_S4_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:58.402059+00:00
-- url     : https://prove2.me/theorems/de0577ea-942b-583e-83be-f3933e245bf7
-- title:
--   Lemma S4.25 — overhang removal dominates every other environment in squared F-symbols
-- statement:
--   Let $[\lambda]$ be a valid environment for $[\varsigma]$ with $m\ge1$ outputs, fix a target $k$ with $\Delta_{k,k+1}\ge1$, and let $[\mu]$ be given by the overhang removal rule. If $[\lambda]\ne[\mu]$, then the vector of squared F-symbols $(F[\lambda;\varsigma-e_i]^2)_{i=k}^{d}$ is dominated by $(F[\mu;\varsigma-e_i]^2)_{i=k}^{d}$ in the sense of partial sums from $i=k$:
--
--   $$\sum_{i=k}^{j}F\big[[\lambda]\,[m-1]\,[1];[\varsigma-e_i]\,[m];[\varsigma]\big]^2\le\sum_{i=k}^{j}F\big[[\mu]\,[m-1]\,[1];[\varsigma-e_i]\,[m];[\varsigma]\big]^2\quad(k\le j\le d),$$
--
--   with strict inequality at $j=k$. Since the off-target single-output utilities are ordered, this implies that overhang removal maximizes the one-site utility in many regimes.
--
--   Differences from the source:
--   - reading: the domination relation ≺ of Eq. (S221) → partial sums from i = k up to every j ≥ k, as in Eqs. (S222) and (S231); reason: the relation the proof establishes and the corollaries use
--   - reading: 'at the index i = k the domination holds with strict inequality' → F_λ(k)² < F_µ(k)²; reason: the j = k partial sum
--   - encoding: F-symbol F[[λ][m−1][1]; [ς−e_i][m]; [ς]] → fSymbol: the square root of Eq. (S19)'s radicand when [ς − e_i] is valid, 0 otherwise; reason: Eq. (S19)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.25, p. 35 (PDF 51)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.25 (Domination of F-symbols), PDF 51. For a valid environment `[λ] ≠ [µ]` of `[ς]`
(`m ≥ 1`), target `k` with `∆_{k,k+1} ≥ 1`, and `[µ]` the overhang removal rule, the vector
`(F[λ; ς − e_i]²)_{i=k}^{d}` is dominated by `(F[µ; ς − e_i]²)_{i=k}^{d}` in the sense of partial sums
from `i = k` (Eqs. (S221), (S222), (S231)), and strictly at `i = k`. -/
theorem lemma_S4_25 {d : ℕ} (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m)
    (hlam : IsValidEnv ς lam m) (k : Fin d)
    (hgap : ∀ h : k.val + 1 < d, 1 ≤ ς k - ς (nextRow k h))
    (hne : lam ≠ overhangRemoval ς k m) :
    (∀ j : Fin d, k ≤ j →
      ∑ i ∈ Finset.Icc k j, fSymbol ς lam m i ^ 2 ≤
        ∑ i ∈ Finset.Icc k j, fSymbol ς (overhangRemoval ς k m) m i ^ 2) ∧
    fSymbol ς lam m k ^ 2 < fSymbol ς (overhangRemoval ς k m) m k ^ 2 := by sorry

end GeneralQPA
