-- Prove2me | Theorems.hex_df.hex_cd.Thm_GlobalTheory_SecForm_DdcValues_coefwise_dbar_sum
-- name    : GlobalTheory.SecForm.DdcValues.coefwise_dbar_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:21:56.661418+00:00
-- url     : https://prove2.me/theorems/dfcd2580-64d0-5b3f-9450-8ad5c7e15e79
-- title:
--   Ddc Values: coefwise dbar sum
-- statement:
--   The Ddc Values construction uses the coefwise dbar sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L32-L46

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcValues
variable {n : ℕ}

theorem GlobalTheory.SecForm.DdcValues.coefwise_dbar_sum {ι : Type} [Fintype ι] {g : ι → V n → ℂ} (w : ι → Alt n) {v : V n}
    (hg : ∀ i, DifferentiableAt ℝ (g i) v) (ξ : V n) :
    coefwise (fun f => dbar f v ξ) (fun x => ∑ i, g i x • w i) = ∑ i, dbar (g i) v ξ • w i := by sorry
