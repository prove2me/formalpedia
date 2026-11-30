-- Prove2me | Theorems.hex_ed.hex_eb.Thm_GlobalTheory_MatUnitIso_phiL_apply
-- name    : GlobalTheory.MatUnitIso.phiL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:25:00.927581+00:00
-- url     : https://prove2.me/theorems/edebc19f-1b26-5d36-8464-64fbc2cdec5e
-- title:
--   Mat Unit Iso: phi L apply
-- statement:
--   The Mat Unit Iso construction uses the phi L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryHaarBallLowerBound.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryHaarBallLowerBound.lean#L18-L19

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryHaarBallLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.MatUnitIso
variable {k K B : Type} [Field k] [CommRing K] [Ring B] [Algebra k K] [Algebra k B]

theorem GlobalTheory.MatUnitIso.phiL_apply {n : ℕ} (ι : K →ₐ[k] B) (E : Fin n → Fin n → B) (M) :
    phiL ι E M = ∑ a, ∑ b, ι (M a b) * E a b := by sorry
