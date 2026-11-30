-- Prove2me | Theorems.hex_fc.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_listOp
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.isSmoothVector_listOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:02:37.396086+00:00
-- url     : https://prove2.me/theorems/fc4e1a7a-b7bf-5ef3-8607-99850e5166d4
-- title:
--   Is Exp Lie Algebra: is Smooth Vector list Op
-- statement:
--   The Is Exp Lie Algebra construction uses the is Smooth Vector list Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2BumpFunctions/ParametrixLie.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2BumpFunctions/ParametrixLie.lean#L36-L39

import Mathlib
import Definitions.hex_18.hex_fd.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_Parametrix
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_d2.hex_be.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaarCoord
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.isSmoothVector_listOp {v : E} (hv : h.IsSmoothVector π v) :
    ∀ L : List 𝔤, h.IsSmoothVector π (h.listOp π L v)
  := by sorry
