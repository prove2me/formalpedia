-- Prove2me | Theorems.hex_eb.hex_3c.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_add_two_pi
-- name    : GroundTheory.Automorphic.ArchWhittaker.kMat_add_two_pi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:44:30.426433+00:00
-- url     : https://prove2.me/theorems/eb3c2df9-1c0d-56e1-8377-3c83a0929a59
-- title:
--   Arch Whittaker: k Mat add two pi
-- statement:
--   The Arch Whittaker construction uses the k Mat add two pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L17-L18

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.kMat_add_two_pi (θ : ℝ) : kMat (θ + 2 * π) = kMat θ := by sorry
