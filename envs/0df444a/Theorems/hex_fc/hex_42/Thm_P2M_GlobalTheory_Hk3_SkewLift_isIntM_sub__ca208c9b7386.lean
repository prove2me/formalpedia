-- Prove2me | Theorems.hex_fc.hex_42.Thm_P2M_GlobalTheory_Hk3_SkewLift_isIntM_sub__ca208c9b7386
-- name    : P2M_GlobalTheory_Hk3_SkewLift_isIntM_sub__ca208c9b7386
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:36.110578+00:00
-- url     : https://prove2.me/theorems/fc428444-3681-5757-9041-4bdfb89f1946
-- title:
--   P2 M Global Theory Hk3 Skew Lift is Int M sub  ca208c9b7386: P2 M Global Theory Hk3 Skew Lift is Int M sub  ca208c9b7386
-- statement:
--   The P2 M Global Theory Hk3 Skew Lift is Int M sub  ca208c9b7386 construction uses the P2 M Global Theory Hk3 Skew Lift is Int M sub  ca208c9b7386 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean#L22-L23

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

theorem P2M_GlobalTheory_Hk3_SkewLift_isIntM_sub__ca208c9b7386 [Valued L (WithZero (Multiplicative ℤ))] {a b : Type} {M N : Matrix a b L} (hM : IsIntM M) (hN : IsIntM N) : IsIntM (M - N) := by sorry

alias «GlobalTheory».«Hk3».«SkewLift».«isIntM_sub'» := P2M_GlobalTheory_Hk3_SkewLift_isIntM_sub__ca208c9b7386
