-- Prove2me | Theorems.hex_ef.hex_24.Thm_GlobalTheory_PoincareGrowth_levi_sum_sub
-- name    : GlobalTheory.PoincareGrowth.levi_sum_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:14:57.949465+00:00
-- url     : https://prove2.me/theorems/ef245177-645e-496a-915f-3b2c5549d3ed
-- title:
--   Poincare Growth: levi sum sub
-- statement:
--   The Poincare Growth construction uses the levi sum sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormTwoSidedBound.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormTwoSidedBound.lean#L23-L43

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PoincareGrowth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.PoincareGrowth.levi_sum_sub {ι κ : Type} [Fintype ι] [Fintype κ] (g : κ → (ι → ℂ) → ℝ) (a : ℝ)
    (z w : ι → ℂ) (hg : ∀ i, ContDiffAt ℝ 2 (g i) z) :
    levi (fun y => ∑ i, g i y - a) z w = ∑ i, levi (g i) z w := by sorry
