-- Prove2me | Theorems.hex_f7.hex_d3.Thm_GlobalTheory_WeightOrderLemmas_eq_zero_of_fock
-- name    : GlobalTheory.WeightOrderLemmas.eq_zero_of_fock
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:03.9042+00:00
-- url     : https://prove2.me/theorems/f7d322de-b7a8-5409-9ebe-0758bfb5725f
-- title:
--   Weight Order Lemmas: eq zero of fock
-- statement:
--   The Weight Order Lemmas construction uses the eq zero of fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L219-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L219-L225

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
variable {σ : Type} [Fintype σ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.eq_zero_of_fock [CharZero K] (g : MvPolynomial σ K) (h : ∀ m, fock σ K (monomial m 1) g = 0) : g = 0 := by sorry
