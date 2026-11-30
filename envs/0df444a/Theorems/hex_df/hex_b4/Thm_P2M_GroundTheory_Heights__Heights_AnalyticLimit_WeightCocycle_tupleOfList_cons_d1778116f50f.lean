-- Prove2me | Theorems.hex_df.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_cons_d1778116f50f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_cons_d1778116f50f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:01.302127+00:00
-- url     : https://prove2.me/theorems/dfb4700b-449e-532b-b9f7-357b37be72c4
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List cons d1778116f50f: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List cons d1778116f50f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List cons d1778116f50f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List cons d1778116f50f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L21-L24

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_cons_d1778116f50f (e : ℕ) (x : LocPot X) (L : List (LocPot X)) :
    tupleOfList (e + 1) (x :: L) = Fin.cons x (tupleOfList e L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«tupleOfList_cons» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_cons_d1778116f50f
