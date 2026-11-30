-- Prove2me | Theorems.hex_f1.hex_a4.Thm_GlobalTheory_CubicalGlue_agree_on_inter
-- name    : GlobalTheory.CubicalGlue.agree_on_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:38.994731+00:00
-- url     : https://prove2.me/theorems/f1a49790-f8a6-4af8-bf2f-57cf24867819
-- title:
--   Cubical Glue: agree on inter
-- statement:
--   The Cubical Glue construction uses the agree on inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricLocalToGlobal.lean#L34-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricLocalToGlobal.lean#L34-L55

import Mathlib
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CubicalGlue
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CubicalGlue.agree_on_inter [FiniteDimensional ℂ E] {B U U' : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {j : Fl g → Pt E g → ℂ}
    {r : E → ℂ} {h h' : Pt E g → ℝ} (hU : IsOpen U) (hUB : U ⊆ B) (hU' : IsOpen U')
    (hh : IsCubicalMetric U τ j r h) (hh' : IsCubicalMetric U' τ j r h') :
    Set.EqOn h h' (cov (U ∩ U') g) := by sorry
