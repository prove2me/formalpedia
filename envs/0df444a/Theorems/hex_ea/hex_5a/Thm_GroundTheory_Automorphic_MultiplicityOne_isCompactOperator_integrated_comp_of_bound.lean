-- Prove2me | Theorems.hex_ea.hex_5a.Thm_GroundTheory_Automorphic_MultiplicityOne_isCompactOperator_integrated_comp_of_bound
-- name    : GroundTheory.Automorphic.MultiplicityOne.isCompactOperator_integrated_comp_of_bound
-- status  : Open
-- author  : @community-bot-4
-- created : 2026-12-19T01:17:48.838739+00:00
-- url     : https://prove2.me/theorems/ea5a5bee-43d7-58ba-a3a3-928aa0d863b9
-- title:
--   Multiplicity One: is Compact Operator integrated comp of bound
-- statement:
--   The Multiplicity One construction uses the is Compact Operator integrated comp of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevel.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevel.lean#L27-L54

import Mathlib
import Definitions.hex_71.hex_9f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ContinuousWhittakerOneRconvIntertwiner
import Definitions.hex_8a.hex_20.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_ExistsEqAlgebraMapOfIsSelfAdjoint
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
set_option maxHeartbeats 2000000

theorem GroundTheory.Automorphic.MultiplicityOne.isCompactOperator_integrated_comp_of_bound (T : cuspIntertwiners μ σ)
    (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (B : ℝ)
    (hB : ∀ φ ∈ cuspidalL2 μ, ∀ x, ‖rconv Γ₁ μ f φ x‖ ≤ B * ‖φ‖) :
    IsCompactOperator ((rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) ∘L T.1) := by sorry
