-- Prove2me | Theorems.hex_f0.hex_31.Thm_GlobalTheory_LeviLogChain_levi_log
-- name    : GlobalTheory.LeviLogChain.levi_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:36.342365+00:00
-- url     : https://prove2.me/theorems/f031b904-066a-48d1-b988-6682e6f6fd9d
-- title:
--   Levi Log Chain: levi log
-- statement:
--   The Levi Log Chain construction uses the levi log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L53-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L53-L74

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}

theorem GlobalTheory.LeviLogChain.levi_log {r : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (hr : ContDiffAt ℝ 2 r z) (hz : 0 < r z)
    (w : Fin e → ℂ) :
    levi (fun x => Real.log (r x)) z w = levi r z w / r z -
      ((fderiv ℝ r z w ^ 2 + fderiv ℝ r z (Complex.I • w) ^ 2) / 4) / r z ^ 2 := by sorry
