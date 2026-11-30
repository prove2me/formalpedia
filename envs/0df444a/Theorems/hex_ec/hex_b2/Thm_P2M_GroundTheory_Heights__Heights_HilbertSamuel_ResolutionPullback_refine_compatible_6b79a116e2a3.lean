-- Prove2me | Theorems.hex_ec.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_refine_compatible_6b79a116e2a3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_refine_compatible_6b79a116e2a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:26.045773+00:00
-- url     : https://prove2.me/theorems/ecb2818e-d967-590e-aef6-0f4a7d849359
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback refine compatible 6b79a116e2a3: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback refine compatible 6b79a116
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback refine compatible 6b79a116e2a3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback refine compatible 6b79a116e2a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L40-L42

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable (A : FinHolAtlas e X) {m : ℕ} (j : Fin m → Fin A.n) (V : Fin m → Set X)
    (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ (A.chart (j i)).source ∩ V i)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_refine_compatible_6b79a116e2a3 : (refine A j V hV hcov).Compatible A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«refine_compatible» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_refine_compatible_6b79a116e2a3
