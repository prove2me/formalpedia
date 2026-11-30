-- Prove2me | Theorems.hex_f7.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_eval_eq_zero_iff_of_sameOrbit_d98fc9cd2399
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_eval_eq_zero_iff_of_sameOrbit_d98fc9cd2399
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:13:44.529194+00:00
-- url     : https://prove2.me/theorems/f7abc97f-bad7-46d4-9838-e348876af354
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form eval eq zero iff of same Orbit d98fc9cd2399: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form eval eq zero iff of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form eval eq zero iff of same Orbit d98fc9cd2399 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form eval eq zero iff of same Orbit d98fc9cd2399 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L62-L67

import Mathlib
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_88.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResNullForm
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology Set
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResNullForm
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_eval_eq_zero_iff_of_sameOrbit_d98fc9cd2399 {G : MRing ι} {dG : K → ℕ} (hG : IsMultiHomog G dG)
    {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    eval z (map (Int.castRingHom ℂ) G) = 0 ↔ eval z' (map (Int.castRingHom ℂ) G) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResNullForm».«eval_eq_zero_iff_of_sameOrbit» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_eval_eq_zero_iff_of_sameOrbit_d98fc9cd2399
