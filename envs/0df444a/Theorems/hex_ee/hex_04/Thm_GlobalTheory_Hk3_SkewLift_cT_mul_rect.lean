-- Prove2me | Theorems.hex_ee.hex_04.Thm_GlobalTheory_Hk3_SkewLift_cT_mul_rect
-- name    : GlobalTheory.Hk3.SkewLift.cT_mul_rect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:06.729808+00:00
-- url     : https://prove2.me/theorems/ee04be14-4c2c-5efb-8e2f-6019263169bf
-- title:
--   Skew Lift: c T mul rect
-- statement:
--   The Skew Lift construction uses the c T mul rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean#L18-L20

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
import Definitions.hex_20.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralSkewHermitianLiftModUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SkewLift
open GlobalTheory.Hk3.CayleyPhase GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L]

theorem GlobalTheory.Hk3.SkewLift.cT_mul_rect (σ : L →+* L) {a b c : Type} [Fintype b] (M : Matrix a b L) (N : Matrix b c L) :
    Formalism.UG.cT σ (M * N) = Formalism.UG.cT σ N * Formalism.UG.cT σ M := by sorry
