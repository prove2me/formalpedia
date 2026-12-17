-- Prove2me | Theorems.hex_f7.hex_48.Thm_GlobalTheory_LineForm_PolyId_eval_lhs
-- name    : GlobalTheory.LineForm.PolyId.eval_lhs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:25:50.325855+00:00
-- url     : https://prove2.me/theorems/f748ab61-d0df-54f3-8528-0c52668ceea3
-- title:
--   Poly Id: eval lhs
-- statement:
--   The Poly Id construction uses the eval lhs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L89-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L89-L116

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolyId

theorem GlobalTheory.LineForm.PolyId.eval_lhs (a b : ℝ) (hab : a ≠ b) (m : ℕ) :
    eval ![a + b, a * b] (∑ j ∈ Finset.range (m + 1),
      C ((-1) ^ j * (m.choose j : ℝ) / (m + j + 1 : ℝ)) * X 0 ^ (m - j) * hs (m + j))
      = ∫ t in (0:ℝ)..1, (t * a + (1 - t) * b) ^ m * (a + b - (t * a + (1 - t) * b)) ^ m := by sorry
