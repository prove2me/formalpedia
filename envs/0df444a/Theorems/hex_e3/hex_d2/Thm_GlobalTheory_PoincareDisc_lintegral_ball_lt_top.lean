-- Prove2me | Theorems.hex_e3.hex_d2.Thm_GlobalTheory_PoincareDisc_lintegral_ball_lt_top
-- name    : GlobalTheory.PoincareDisc.lintegral_ball_lt_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:39.373602+00:00
-- url     : https://prove2.me/theorems/e3d2f72e-de25-4f0c-9755-189e273beb3a
-- title:
--   Poincare Disc: lintegral ball lt top
-- statement:
--   The Poincare Disc construction uses the lintegral ball lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDisc.lean#L39-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDisc.lean#L39-L85

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincareDisc
open Real Set Filter Topology
open scoped ENNReal

theorem GlobalTheory.PoincareDisc.lintegral_ball_lt_top (r : ℝ) (hr : r ≤ 1 / 2) :
    ∫⁻ u in Metric.ball (0 : ℂ) r, ENNReal.ofReal (1 / (‖u‖ ^ 2 * tOf u ^ 2)) < ⊤ := by sorry
