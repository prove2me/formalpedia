-- Prove2me | Theorems.hex_ef.hex_ee.Thm_GlobalTheory_ProdNormSum_sum_prod_inv_one_add_norm_pow_le
-- name    : GlobalTheory.ProdNormSum.sum_prod_inv_one_add_norm_pow_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:49.336824+00:00
-- url     : https://prove2.me/theorems/efeed360-716a-4dc8-9025-ff805ebc7ac4
-- title:
--   Prod Norm Sum: sum prod inv one add norm pow le
-- statement:
--   The Prod Norm Sum construction uses the sum prod inv one add norm pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L133-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L133-L219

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

theorem GlobalTheory.ProdNormSum.sum_prod_inv_one_add_norm_pow_le (ι : Type) [Fintype ι] (n : ℕ) (hn : 1 ≤ n)
    (s : Finset (ι → EuclideanSpace ℂ (Fin n)))
    (hsep : ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → ∃ τ, 1 ≤ ‖w τ - w' τ‖) :
    ∑ w ∈ s, ∏ τ, ((1 + ‖w τ‖) ^ (2 * n + 4))⁻¹ ≤
      ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n)) ^ Fintype.card ι := by sorry
