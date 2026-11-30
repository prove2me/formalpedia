-- Prove2me | Theorems.hex_e7.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:48.658376+00:00
-- url     : https://prove2.me/theorems/e748e618-97b7-5345-9bb4-b40995eb9a50
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth torus Smul mem mc Pts 69b9195d6243: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth torus Smul mem mc Pt
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth torus Smul mem mc Pts 69b9195d6243 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth torus Smul mem mc Pts 69b9195d6243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L150-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L150-L164

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243 {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts P) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) : torusSmul c z ∈ mcPts P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«torusSmul_mem_mcPts» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243
