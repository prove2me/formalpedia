-- Prove2me | Theorems.hex_f4.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pt_eS_c392d36125f6
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pt_eS_c392d36125f6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:36:24.804643+00:00
-- url     : https://prove2.me/theorems/f4a2237f-e6b8-50e9-ad5b-bceb65f47b07
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pt e S c392d36125f6: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pt e S c392d36125f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pt e S c392d36125f6 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pt e S c392d36125f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L128-L131

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pt_eS_c392d36125f6 {k : K} {j : ι k} (h : j ≠ jj k) : pt jj (eS ι ⟨k, eK jj k ⟨j, h⟩⟩) = ⟨k, j⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«pt_eS» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pt_eS_c392d36125f6
