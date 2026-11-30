-- Prove2me | Theorems.hex_e6.hex_df.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_diag_eq
-- name    : GroundTheory.Automorphic.RightCosetSpace.integral_diag_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:26.277474+00:00
-- url     : https://prove2.me/theorems/e6df7349-b174-5a10-b78e-300d367b5733
-- title:
--   Right Coset Space: integral diag eq
-- statement:
--   The Right Coset Space construction uses the integral diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L101-L106

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.integral_diag_eq (f : CompactlySupportedContinuousMap G ℂ) :
    ∫ x, quotientKernel Γ f (x, x) ∂quotientMeasure Γ μ =
      ∫ x in fundamentalDomain Γ, ∑' γ : Γ, f (x⁻¹ * γ * x) ∂μ := by sorry
