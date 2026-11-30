-- Prove2me | Theorems.hex_fc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pot_eq_78f7eb0c7ba9
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pot_eq_78f7eb0c7ba9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:53.693394+00:00
-- url     : https://prove2.me/theorems/fc2d5cf6-ee8d-5aa3-ad70-84c094011e1d
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pot eq 78f7eb0c7ba9: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pot eq 78f7eb0c7ba9
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pot eq 78f7eb0c7ba9 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison pot eq 78f7eb0c7ba9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L194-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L194-L200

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pot_eq_78f7eb0c7ba9 {e : ℕ} (L : Fin e → HermLine ι) (j : Fin e) (w : (Σ k, ι k) → ℂ)
    (hw : ∀ k, w ⟨k, jj k⟩ ≠ 0) :
    pot L j w = pot L j (ins jj (nrm jj w)) + ∑ k, ((L j).a k : ℝ) * Real.log ‖w ⟨k, jj k⟩‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«pot_eq» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pot_eq_78f7eb0c7ba9
