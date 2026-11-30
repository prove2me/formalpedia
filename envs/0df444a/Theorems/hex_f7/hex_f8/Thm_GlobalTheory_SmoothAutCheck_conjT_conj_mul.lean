-- Prove2me | Theorems.hex_f7.hex_f8.Thm_GlobalTheory_SmoothAutCheck_conjT_conj_mul
-- name    : GlobalTheory.SmoothAutCheck.conjT_conj_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:20:42.141059+00:00
-- url     : https://prove2.me/theorems/f7f8fd1f-8fbc-5187-a6dc-3ebca4f3f201
-- title:
--   Smooth Aut Check: conj T conj mul
-- statement:
--   The Smooth Aut Check construction uses the conj T conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean#L28-L31

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmoothAutCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.SmoothAutCheck.conjT_conj_mul (hH : Hᴴ = H) (hu : IsUnit H.det) (Z : Matrix (Fin n) (Fin n) ℂ) :
    (-(H⁻¹ * Zᴴ * H))ᴴ * H = -(H * Z) := by sorry
