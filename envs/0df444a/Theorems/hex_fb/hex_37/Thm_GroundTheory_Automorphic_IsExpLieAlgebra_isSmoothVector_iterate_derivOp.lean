-- Prove2me | Theorems.hex_fb.hex_37.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_iterate_derivOp
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.isSmoothVector_iterate_derivOp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:44:09.414134+00:00
-- url     : https://prove2.me/theorems/fb375b31-c839-54ff-b581-fe92869d0c23
-- title:
--   Is Exp Lie Algebra: is Smooth Vector iterate deriv Op
-- statement:
--   The Is Exp Lie Algebra construction uses the is Smooth Vector iterate deriv Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L136-L142

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Filter Topology Polynomial
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
variable [CompleteSpace E]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.isSmoothVector_iterate_derivOp {v : E} (hv : h.IsSmoothVector π v) (Y : 𝔤) (k : ℕ) :
    h.IsSmoothVector π ((h.derivOp π Y)^[k] v) := by sorry
