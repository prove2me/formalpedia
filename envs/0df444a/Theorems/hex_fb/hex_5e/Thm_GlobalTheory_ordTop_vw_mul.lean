-- Prove2me | Theorems.hex_fb.hex_5e.Thm_GlobalTheory_ordTop_vw_mul
-- name    : GlobalTheory.ordTop_vw_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:13:10.686303+00:00
-- url     : https://prove2.me/theorems/fb5e61e0-0277-4178-b869-7b1611a4e6f2
-- title:
--   Global Theory: ord Top vw mul
-- statement:
--   The Global Theory construction uses the ord Top vw mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsBasisKaehlerOfAlgebraicIndependent.lean#L243-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsBasisKaehlerOfAlgebraicIndependent.lean#L243-L249

import Mathlib
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped BigOperators TensorProduct nonZeroDivisors
open Module KaehlerDifferential IsLocalRing
variable (V : Type*) {F : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F]
  [Algebra V F] [IsFractionRing V F]

theorem GlobalTheory.ordTop_vw_mul (f g : F) : ordTop_vw V (f * g) = ordTop_vw V f + ordTop_vw V g := by sorry
