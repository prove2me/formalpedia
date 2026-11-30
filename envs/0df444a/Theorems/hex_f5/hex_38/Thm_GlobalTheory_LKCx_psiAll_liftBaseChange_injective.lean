-- Prove2me | Theorems.hex_f5.hex_38.Thm_GlobalTheory_LKCx_psiAll_liftBaseChange_injective
-- name    : GlobalTheory.LKCx.psiAll_liftBaseChange_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:21.945652+00:00
-- url     : https://prove2.me/theorems/f538a610-6266-5b0f-92ac-1b04b6c6ade5
-- title:
--   LKCx: psi All lift Base Change injective
-- statement:
--   The LKCx construction uses the psi All lift Base Change injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L106-L118

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIntersectionEqualsPointsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.psiAll_liftBaseChange_injective (G : HTGroup p) :
    Function.Injective ((psiAll G).liftBaseChange ℝ) := by sorry
