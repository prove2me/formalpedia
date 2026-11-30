-- Prove2me | Theorems.hex_f6.hex_bd.Thm_LevelTowerAlt_Sg_MS_inv
-- name    : LevelTowerAlt.Sg.MS.inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:11:51.141516+00:00
-- url     : https://prove2.me/theorems/f6bd00be-4d55-5683-8942-f13881b20dff
-- title:
--   MS: inv
-- statement:
--   The MS construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L121-L130

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {X : Type} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {U : Set X} {l m p : Type}

theorem LevelTowerAlt.Sg.MS.inv [Fintype m] [DecidableEq m] {A : X → Matrix m m ℂ} (hA : MS 𝕜 U A) (h : ∀ t ∈ U, (A t).det ≠ 0) :
    MS 𝕜 U (fun t => (A t)⁻¹) := by sorry
