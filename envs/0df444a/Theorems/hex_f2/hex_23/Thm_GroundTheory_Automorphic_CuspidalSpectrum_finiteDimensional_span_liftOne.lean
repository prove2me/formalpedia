-- Prove2me | Theorems.hex_f2.hex_23.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finiteDimensional_span_liftOne
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.finiteDimensional_span_liftOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:22:22.800482+00:00
-- url     : https://prove2.me/theorems/f223d24a-44e7-5268-98d9-79378344bfc0
-- title:
--   Cuspidal Spectrum: finite Dimensional span lift One
-- statement:
--   The Cuspidal Spectrum construction uses the finite Dimensional span lift One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L81-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L81-L107

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.finiteDimensional_span_liftOne (W : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ₁ μ)))
    [FiniteDimensional ℂ W] (hW : ∀ w ∈ W, ∃ F, IsContRep μ w F)
    (S : Set (AdelicGLn.AdelicGL K n → ℂ))
    (hS : ∀ f ∈ S, ∃ w ∈ W, ∃ F, IsContRep μ w F ∧ f = liftOne F) :
    FiniteDimensional ℂ (Submodule.span ℂ S) := by sorry
