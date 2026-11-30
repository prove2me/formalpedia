-- Prove2me | Theorems.hex_f2.hex_ba.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_wordSum
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.exists_wordSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:51:14.672433+00:00
-- url     : https://prove2.me/theorems/f2bab4ce-af89-5c1f-9977-820d3c37165d
-- title:
--   Is Exp Lie Algebra: exists word Sum
-- statement:
--   The Is Exp Lie Algebra construction uses the exists word Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L78-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L78-L101

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.exists_wordSum (u : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra) :
    ∃ L : List (ℂ × List 𝔤), ∀ v : h.smoothVectors π, (h.uAction π u v : E) = h.wordSum π L v := by sorry
