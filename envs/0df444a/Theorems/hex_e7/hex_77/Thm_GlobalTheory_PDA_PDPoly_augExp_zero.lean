-- Prove2me | Theorems.hex_e7.hex_77.Thm_GlobalTheory_PDA_PDPoly_augExp_zero
-- name    : GlobalTheory.PDA.PDPoly.augExp_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:16.640238+00:00
-- url     : https://prove2.me/theorems/e7772b45-1d92-5d89-99dc-647ac9113d70
-- title:
--   PDPoly: aug Exp zero
-- statement:
--   The PDPoly construction uses the aug Exp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L172-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L172-L173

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

theorem GlobalTheory.PDA.PDPoly.augExp_zero (Q : PDPoly B) : Q.augExp 0 = 1 := by sorry
