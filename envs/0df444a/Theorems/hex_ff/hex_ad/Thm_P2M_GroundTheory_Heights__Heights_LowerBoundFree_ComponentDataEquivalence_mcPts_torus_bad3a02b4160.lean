-- Prove2me | Theorems.hex_ff.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentDataEquivalence_mcPts_torus_bad3a02b4160
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentDataEquivalence_mcPts_torus_bad3a02b4160
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:47.244649+00:00
-- url     : https://prove2.me/theorems/ffadbddf-b131-4787-af90-3a7eb68a1580
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Component Data Equivalence mc Pts torus bad3a02b4160: P2 M Ground Theory Heights  Heights Lower Bound Free Component Data Equivalence mc Pts torus
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Component Data Equivalence mc Pts torus bad3a02b4160 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Component Data Equivalence mc Pts torus bad3a02b4160 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/MCoordIdealGenericPointEq.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/MCoordIdealGenericPointEq.lean#L21-L36

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_35.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_DetLineSmooth
import Definitions.hex_15.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveComplexPoint
import Definitions.hex_e7.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualCurvePoint
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.ComponentDataEquivalence
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentDataEquivalence_mcPts_torus_bad3a02b4160 {B : Ideal (MRing ι)} (hB : IsMultiHomogIdeal B) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts B)
    {c : K → ℂ} (hc : ∀ k, c k ≠ 0) : torusSmul c z ∈ mcPts B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ComponentDataEquivalence».«mcPts_torus» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentDataEquivalence_mcPts_torus_bad3a02b4160
