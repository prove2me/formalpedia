-- Prove2me | Theorems.hex_f1.hex_a6.Thm_GlobalTheory_T_limits_of_shift_functionals
-- name    : GlobalTheory.T.limits_of_shift_functionals
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:19:19.774182+00:00
-- url     : https://prove2.me/theorems/f1a6d8dd-c82f-5ffd-9678-c92df8b1736a
-- title:
--   T: limits of shift functionals
-- statement:
--   The T construction uses the limits of shift functionals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitsOfShiftFunctionalsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitsOfShiftFunctionalsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionals
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionalsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.limits_of_shift_functionals : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ) (a b : ℕ → ℝ), 1 ≤ j → j < N → (∀ F : Pol ι N, F.IsHomogeneous (dimFl ι N + 1) → ∃ L : ℝ, Filter.Tendsto (fun B => a B * (∑ τ, shF j τ F) + b B * (∑ τ, totF τ F)) Filter.atTop (nhds L)) → ∃ A b₀ : ℝ, Filter.Tendsto a Filter.atTop (nhds A) ∧ Filter.Tendsto b Filter.atTop (nhds b₀) := by sorry
