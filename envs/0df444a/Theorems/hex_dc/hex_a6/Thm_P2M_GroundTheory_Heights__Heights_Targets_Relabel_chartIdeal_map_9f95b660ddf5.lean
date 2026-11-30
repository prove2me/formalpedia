-- Prove2me | Theorems.hex_dc.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_chartIdeal_map_9f95b660ddf5
-- name    : P2M_GroundTheory_Heights__Heights_Targets_Relabel_chartIdeal_map_9f95b660ddf5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:41:11.103633+00:00
-- url     : https://prove2.me/theorems/dca6aae6-53bc-4372-b7cb-617e5bac384a
-- title:
--   P2 M Ground Theory Heights  Heights Targets Relabel chart Ideal map 9f95b660ddf5: P2 M Ground Theory Heights  Heights Targets Relabel chart Ideal map 9f95b660ddf5
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Relabel chart Ideal map 9f95b660ddf5 construction uses the P2 M Ground Theory Heights  Heights Targets Relabel chart Ideal map 9f95b660ddf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/RelabelTransport.lean#L135-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/RelabelTransport.lean#L135-L149

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_51.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_PNefOnFibresRelabel
import Definitions.hex_5b.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_RelabelTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets GroundTheory.Heights₂.Heights.Targets.Relabel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]
  (e : K ≃ K') (h : ∀ k, ι k ≃ ι' (e k))

theorem P2M_GroundTheory_Heights__Heights_Targets_Relabel_chartIdeal_map_9f95b660ddf5 (V : Ideal (MRingOver F ι)) (i' : ∀ k', ι' k') :
    chartIdeal (V.map (ringEquiv F e h)) i' =
      (chartIdeal V fun k => (h k).symm (i' (e k))).map (ringEquiv F e h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«Relabel».«chartIdeal_map» := P2M_GroundTheory_Heights__Heights_Targets_Relabel_chartIdeal_map_9f95b660ddf5
