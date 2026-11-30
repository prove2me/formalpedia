-- Prove2me | Theorems.hex_e2.hex_89.Thm_GlobalTheory_ProdNormSum_lattice_sum_le
-- name    : GlobalTheory.ProdNormSum.lattice_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:58.123537+00:00
-- url     : https://prove2.me/theorems/e2899cb2-e0a6-45d3-8703-65bd78218c85
-- title:
--   Prod Norm Sum: lattice sum le
-- statement:
--   The Prod Norm Sum construction uses the lattice sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L225-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L225-L278

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum

theorem GlobalTheory.ProdNormSum.lattice_sum_le : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ)
    (Λ : AddSubgroup (ι → EuclideanSpace ℂ (Fin n))) (R : ℝ), 1 ≤ n → 1 < R →
    (∀ w ∈ Λ, w ≠ 0 → R ≤ ∏ τ, ‖w τ‖) → ∀ s : Finset (ι → EuclideanSpace ℂ (Fin n)),
    (∀ w ∈ s, w ∈ Λ ∧ w ≠ 0) →
    ∑ w ∈ s, ∏ τ, (((1 + ‖w τ‖) / 3) ^ (2 * n + 5))⁻¹ ≤
      Real.exp ((6 * n + 9) * Fintype.card ι) / R := by sorry
