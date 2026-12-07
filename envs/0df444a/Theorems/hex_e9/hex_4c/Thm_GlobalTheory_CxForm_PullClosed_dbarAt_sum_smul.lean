-- Prove2me | Theorems.hex_e9.hex_4c.Thm_GlobalTheory_CxForm_PullClosed_dbarAt_sum_smul
-- name    : GlobalTheory.CxForm.PullClosed.dbarAt_sum_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:21:10.813484+00:00
-- url     : https://prove2.me/theorems/e94c1e62-adf7-52a9-8d53-6e45c46e49cc
-- title:
--   Pull Closed: dbar At sum smul
-- statement:
--   The Pull Closed construction uses the dbar At sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPullbackHolomorphicZero.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPullbackHolomorphicZero.lean#L38-L60

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullClosed
open GlobalTheory.CxForm.FormMul
variable {n m : ℕ}
open Set Filter Topology
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullClosed.dbarAt_sum_smul {ι : Type} [Fintype ι] {v : _root_.ReciprocityTheory.L2DbarEstimates.V n}
    {f : ι → _root_.ReciprocityTheory.L2DbarEstimates.V n → ℂ} (e : ι → _root_.GlobalTheory.CxForm.Alt n)
    (hf : ∀ i, DifferentiableAt ℝ (f i) v) :
    _root_.GlobalTheory.CxForm.dbarAt (fun x => ∑ i, f i x • e i) v =
      ∑ a, ∑ i, _root_.GlobalTheory.dbar (f i) v (_root_.GlobalTheory.GoodMetric.coordVec a) •
        (_root_.GlobalTheory.CxForm.dzb a * e i) := by sorry
