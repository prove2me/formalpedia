-- Prove2me | Theorems.hex_ed.hex_d0.Thm_GlobalTheory_RemoveBlock_blockM_above
-- name    : GlobalTheory.RemoveBlock.blockM_above
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:24:37.517941+00:00
-- url     : https://prove2.me/theorems/edd00d10-09d8-541c-8e60-a336a7d7eee9
-- title:
--   Remove Block: block M above
-- statement:
--   The Remove Block construction uses the block M above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L217-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L217-L225

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m)
include hj

theorem GlobalTheory.RemoveBlock.blockM_above {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j) {x : ℚ} (hx : x ∈ (grid D τ).blockM l) :
    -((grid D τ).e (j + 1) : ℚ) + ((D.R.t : ℚ) + 3) / 2 < x := by sorry
