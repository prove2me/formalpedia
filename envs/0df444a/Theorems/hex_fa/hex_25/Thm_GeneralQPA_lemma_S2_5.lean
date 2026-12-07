-- Prove2me | Theorems.hex_fa.hex_25.Thm_GeneralQPA_lemma_S2_5
-- name    : GeneralQPA.lemma_S2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:13.287173+00:00
-- url     : https://prove2.me/theorems/fa25a7cf-efb1-57de-a31c-954726554dd4
-- title:
--   Lemma S2.5 — concentration of the normalized SW row gaps at the spectral gaps
-- statement:
--   Let $p$ be a sorted spectrum and $[\varsigma]\sim\mathrm{SW}(p,n)$, with normalized row gaps $\bar\Delta_{i,j}=(\varsigma_i-\varsigma_j)/n$ and spectral gaps $D_{i,j}=p_i-p_j$. For $\alpha\ge0$ and $1\le k\le d-1$,
--
--   $$\Pr\big(|\bar\Delta_{k,k+1}-D_{k,k+1}|\ge\alpha\big)\le 2e^{-(\sqrt n\,\alpha-4)^2/32},$$
--
--   and, for $2\le k\le d-1$,
--
--   $$\Pr\big(|\bar\Delta_{k-1,k}-D_{k-1,k}|\ge\alpha\ \vee\ |\bar\Delta_{k,k+1}-D_{k,k+1}|\ge\alpha\big)\le 4e^{-(\sqrt n\,\alpha-4)^2/32}.$$
--
--   These dimension-free tail bounds control the atypical sectors in the nonasymptotic bounds.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit → every n (for n = 0 the bound exceeds 1); reason: no instance changes for n ≥ 1
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S2.5, p. 10 (PDF 26)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S2.5 (Upper bound on probability of row-difference deviations), PDF 26. For a sorted
spectrum `p`, `α ≥ 0` and `1 ≤ k ≤ d − 1`: `Pr(|∆̄_{k,k+1} − D_{k,k+1}| ≥ α) ≤ 2e^{−(√n α − 4)²/32}`
(Eq. (S46)); in particular, for `2 ≤ k ≤ d − 1`, the probability that either adjacent gap deviates
by `≥ α` is at most `4e^{−(√n α − 4)²/32}` (Eq. (S47)). Probabilities are under `SW(p, n)`. -/
theorem lemma_S2_5 {d : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (n : ℕ) (α : ℝ)
    (hα : 0 ≤ α) :
    (∀ (k : Fin d) (hk : k.val + 1 < d),
      swPr p n (fun ς => α ≤
          |((ς k - ς (nextRow k hk) : ℤ) : ℝ) / n - specGap p k (nextRow k hk)|) ≤
        2 * Real.exp (-(Real.sqrt n * α - 4) ^ 2 / 32)) ∧
    (∀ (k : Fin d) (hk0 : 0 < k.val) (hk : k.val + 1 < d),
      swPr p n (fun ς =>
          α ≤ |((ς ⟨k.val - 1, by omega⟩ - ς k : ℤ) : ℝ) / n - specGap p ⟨k.val - 1, by omega⟩ k| ∨
          α ≤ |((ς k - ς (nextRow k hk) : ℤ) : ℝ) / n - specGap p k (nextRow k hk)|) ≤
        4 * Real.exp (-(Real.sqrt n * α - 4) ^ 2 / 32)) := by sorry

end GeneralQPA
