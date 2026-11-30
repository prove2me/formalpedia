-- Prove2me | Theorems.hex_e2.hex_db.Thm_GlobalTheory_PDA_IsExpSer_mul
-- name    : GlobalTheory.PDA.IsExpSer.mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:09:04.308597+00:00
-- url     : https://prove2.me/theorems/e2dbdbdc-6e4c-4337-b970-fe7e11db2115
-- title:
--   Is Exp Ser: mul
-- statement:
--   The Is Exp Ser construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L31-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L31-L70

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.IsExpSer.mul {R : Type} [CommRing R] {f g : PowerSeries R} (hf : IsExpSer f) (hg : IsExpSer g) :
    IsExpSer (f * g) := by sorry
