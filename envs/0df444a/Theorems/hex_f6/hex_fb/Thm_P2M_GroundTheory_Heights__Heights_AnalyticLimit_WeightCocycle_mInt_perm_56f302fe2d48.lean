-- Prove2me | Theorems.hex_f6.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:09:17.195659+00:00
-- url     : https://prove2.me/theorems/f6fb7a81-143f-55e0-85b8-bdc229116c8a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int perm 56f302fe2d48: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int perm 56f302fe2d48
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int perm 56f302fe2d48 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int perm 56f302fe2d48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L64-L69

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48 {n : ℕ} (A : FinHolAtlas n X) {L L' : List (LocPot X)} (h : L.Perm L')
    (hn : L.length = n) (g : X → ℝ) :
    mInt A (tupleOfList n L') g = mInt A (tupleOfList n L) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«mInt_perm» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48
