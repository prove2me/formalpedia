-- Prove2me | Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
-- name    : GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:56:55.831287+00:00
-- url     : https://prove2.me/theorems/f8c65ebc-13c3-57ae-b4b6-51da835ea407
-- title:
--   Right Coset Space: rconv CLM apply
-- statement:
--   The Right Coset Space construction uses the rconv CLM apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean#L267-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean#L267-L269

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
variable [IsFiniteMeasureOnCompacts μ]

theorem GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply (f : CompactlySupportedContinuousMap G ℂ) (x : G)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) : rconvCLM Γ μ f x φ = rconv Γ μ f φ x := by sorry

attribute [defeq] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
