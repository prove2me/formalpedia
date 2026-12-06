-- Prove2me | Theorems.hex_e7.hex_85.Thm_GlobalTheory_T_exists_invertibleFamily_eval_span
-- name    : GlobalTheory.T.exists_invertibleFamily_eval_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:33:08.293917+00:00
-- url     : https://prove2.me/theorems/e785edbb-6be1-52c2-91d6-402d3f938d17
-- title:
--   T: exists invertible Family eval span
-- statement:
--   The T construction uses the exists invertible Family eval span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsInvertibleFamilyEvalSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsInvertibleFamilyEvalSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvertibleFamilyEvalSpan
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_28.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvertibleFamilyEvalSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_invertibleFamily_eval_span : ∀ (ι : Type) [Fintype ι] (a : ℕ) (lam : ι → DomWeight a) (n : ι → ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (T : PY ι a →ₗ[ℂ] W), ∃ (m : ℕ) (y : Fin m → ι → Matrix (Fin a) (Fin a) ℂ) (P : Fin m → W), (∀ j, IsInv (y j)) ∧ ∀ F ∈ Vn lam n, T F = ∑ j, evalAt (y j) F • P j := by sorry
