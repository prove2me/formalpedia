-- Prove2me | Theorems.hex_dd.hex_59.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_add_sum_log_4626cd9bf1b6
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_add_sum_log_4626cd9bf1b6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:09.270118+00:00
-- url     : https://prove2.me/theorems/dd593753-6e0a-4e03-92dc-f1f5c6c1d48d
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C add sum log 4626cd9bf1b6: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C add sum log 4626cd9bf1b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C add sum log 4626cd9bf1b6 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C add sum log 4626cd9bf1b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L31-L40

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_add_sum_log_4626cd9bf1b6 {D : ℕ} {α : Type*} (s : Finset α) (φ : (Fin D → ℂ) → ℝ) (c : α → ℝ)
    (g : α → (Fin D → ℂ) → ℂ) (z : Fin D → ℂ) (hφ : ContDiffAt ℝ 2 φ z) (hg : ∀ a, AnalyticAt ℂ (g a) z)
    (hz : ∀ a, g a z ≠ 0) :
    hessC (fun w => φ w + ∑ a ∈ s, c a * Real.log ‖g a w‖) z = hessC φ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«hessC_add_sum_log» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_add_sum_log_4626cd9bf1b6
