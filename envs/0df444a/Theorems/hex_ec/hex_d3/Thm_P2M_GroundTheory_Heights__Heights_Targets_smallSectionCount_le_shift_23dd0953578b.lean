-- Prove2me | Theorems.hex_ec.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Targets_smallSectionCount_le_shift_23dd0953578b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_smallSectionCount_le_shift_23dd0953578b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:52.25532+00:00
-- url     : https://prove2.me/theorems/ecd3fbf4-606e-5475-8f7e-2a7b8232af7c
-- title:
--   P2 M Ground Theory Heights  Heights Targets small Section Count le shift 23dd0953578b: P2 M Ground Theory Heights  Heights Targets small Section Count le shift 23dd0953578b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets small Section Count le shift 23dd0953578b construction uses the P2 M Ground Theory Heights  Heights Targets small Section Count le shift 23dd0953578b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountLower.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountLower.lean#L20-L44

import Mathlib
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_50.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallSectionEventually
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
import Definitions.hex_82.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_smallSectionCount_le_shift_23dd0953578b {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m d : ℕ} {t : Ω}
    (ht : t ∈ chartLat y A.a d) (ht0 : t ≠ 0) (hts : IsSmallH (mCoordIdeal y) y A d t)
    (hfin : {s : chartLat y A.a (m + d) | IsSmallH (mCoordIdeal y) y A (m + d) (s : Ω)}.Finite) :
    smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) m ≤
      smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) (m + d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«smallSectionCount_le_shift» := P2M_GroundTheory_Heights__Heights_Targets_smallSectionCount_le_shift_23dd0953578b
