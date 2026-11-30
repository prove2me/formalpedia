-- Prove2me | Theorems.hex_ec.hex_4d.Thm_GlobalTheory_WeightOrderLemmas_harm_shift
-- name    : GlobalTheory.WeightOrderLemmas.harm_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:59.240019+00:00
-- url     : https://prove2.me/theorems/ec4de636-977f-5564-8172-8292e92b2a93
-- title:
--   Weight Order Lemmas: harm shift
-- statement:
--   The Weight Order Lemmas construction uses the harm shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1010-L1031
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1010-L1031

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.harm_shift (t : Ix) (c : K) {P : MvPolynomial (Lt Ix p q n) K} (hP : ∀ i, lp xl yl i P = 0) :
    (∀ u u' : Fin p, ∀ i, lp xl yl i (shift (t, Sum.inl u) (t, Sum.inl u') c P) = 0) ∧
    (∀ u u' : Fin q, ∀ i, lp xl yl i (shift (t, Sum.inr u) (t, Sum.inr u') c P) = 0) := by sorry
