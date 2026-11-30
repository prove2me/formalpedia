-- Prove2me | Theorems.hex_dc.hex_2b.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_eq_map_fundamentalDomainEquiv
-- name    : GroundTheory.Automorphic.RightCosetSpace.quotientMeasure_eq_map_fundamentalDomainEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:15.191526+00:00
-- url     : https://prove2.me/theorems/dc2b51e0-c204-5237-92aa-367bc12fe485
-- title:
--   Right Coset Space: quotient Measure eq map fundamental Domain Equiv
-- statement:
--   The Right Coset Space construction uses the quotient Measure eq map fundamental Domain Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L326-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L326-L330

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G)

theorem GroundTheory.Automorphic.RightCosetSpace.quotientMeasure_eq_map_fundamentalDomainEquiv :
    quotientMeasure Γ μ = Measure.map (fundamentalDomainEquiv Γ) (μ.comap Subtype.val) := by sorry
