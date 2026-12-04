-- Prove2me | Theorems.hex_e7.hex_a9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivOp_integrated_convDeriv
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integrated_convDeriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:47.844662+00:00
-- url     : https://prove2.me/theorems/e7a919d9-a9d6-5a41-88e1-c88e3df25824
-- title:
--   Is Exp Lie Algebra: deriv Op integrated conv Deriv
-- statement:
--   The Is Exp Lie Algebra construction uses the deriv Op integrated conv Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L216-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L216-L290

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integrated_convDeriv {γ : G → ℂ} (hγ : h.IsTestFunction γ) (w : E) (X : 𝔤) :
    h.derivOp π X (π.integrated μ γ w) = π.integrated μ (h.convDeriv X γ) w := by sorry
