-- Prove2me | Theorems.hex_db.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Targets_contDiffOn_regLog_bb6945e5f7c4
-- name    : P2M_GroundTheory_Heights__Heights_Targets_contDiffOn_regLog_bb6945e5f7c4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T04:43:38.040153+00:00
-- url     : https://prove2.me/theorems/dbdc4346-75ce-5b72-8928-d51090ab69ae
-- title:
--   P2 M Ground Theory Heights  Heights Targets cont Diff On reg Log bb6945e5f7c4: P2 M Ground Theory Heights  Heights Targets cont Diff On reg Log bb6945e5f7c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets cont Diff On reg Log bb6945e5f7c4 construction uses the P2 M Ground Theory Heights  Heights Targets cont Diff On reg Log bb6945e5f7c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/IsMultiHomogPlaneCoordinate.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/IsMultiHomogPlaneCoordinate.lean#L59-L66

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_73.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_IsMultiHomogPlaneCoordinate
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped ContDiff
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_contDiffOn_regLog_bb6945e5f7c4 {A : HermLine ι} (hA : IsSmoothHerm A) (s : MRing ι) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (regLog A s ε) {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«contDiffOn_regLog» := P2M_GroundTheory_Heights__Heights_Targets_contDiffOn_regLog_bb6945e5f7c4
