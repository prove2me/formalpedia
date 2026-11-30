-- Prove2me | Theorems.hex_e8.hex_39.Thm_GlobalTheory_LowestBound_norm_minorProd_le
-- name    : GlobalTheory.LowestBound.norm_minorProd_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:41:59.360938+00:00
-- url     : https://prove2.me/theorems/e8395e76-e75b-5db3-b122-14b9b5c54555
-- title:
--   Lowest Bound: norm minor Prod le
-- statement:
--   The Lowest Bound construction uses the norm minor Prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L158-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L158-L210

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.LowestBound

theorem GlobalTheory.LowestBound.norm_minorProd_le {r p : ℕ} (h : p ≤ r) (la : Fin r → ℤ) (n : ℕ)
    (h1 : ∀ i j : Fin r, i ≤ j → (j : ℕ) < p → la j ≤ la i)
    (h2 : ∀ i j : Fin r, p ≤ (i : ℕ) → i ≤ j → la j ≤ la i)
    (h3 : ∀ i j : Fin r, (i : ℕ) < p → p ≤ (j : ℕ) → la i + n ≤ la j)
    (Y : Matrix (Fin r) (Fin r) ℂ)
    (hY : Yᵀ * (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) * Y.map (starRingEnd ℂ) =
      Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) :
    ‖minorProd la Y‖ * ‖lminor Y ⟨p, Nat.lt_succ_of_le h⟩‖ ^ n ≤ 1 := by sorry
