-- Prove2me | Theorems.hex_ff.hex_bf.Thm_GlobalTheory_WeightOrderLemmas_eq_zero_of_fock_conj
-- name    : GlobalTheory.WeightOrderLemmas.eq_zero_of_fock_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:05.020128+00:00
-- url     : https://prove2.me/theorems/ffbf66cf-c76f-5eca-9d7d-7e3637ada359
-- title:
--   Weight Order Lemmas: eq zero of fock conj
-- statement:
--   The Weight Order Lemmas construction uses the eq zero of fock conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L227-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L227-L245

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

theorem GlobalTheory.WeightOrderLemmas.eq_zero_of_fock_conj (g : MvPolynomial σ ℂ) (h : fock σ ℂ g (map (starRingEnd ℂ) g) = 0) : g = 0 := by sorry
