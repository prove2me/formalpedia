-- Prove2me | Theorems.hex_ee.hex_ad.Thm_GlobalTheory_CxForm_coefwise_add_of
-- name    : GlobalTheory.CxForm.coefwise_add_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:01:08.977712+00:00
-- url     : https://prove2.me/theorems/eead2609-0066-513e-bf9f-8955280a8e3e
-- title:
--   Cx Form: coefwise add of
-- statement:
--   The Cx Form construction uses the coefwise add of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorAtDbarOperatorAtLinearLocal.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorAtDbarOperatorAtLinearLocal.lean#L13-L17

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
noncomputable section
open GlobalTheory GlobalTheory.CxForm
variable {n : ℕ}

theorem GlobalTheory.CxForm.coefwise_add_of {T : (V n → ℂ) → ℂ} {F G : V n → Alt n}
    (h : ∀ S, T (fun x => (bas n).repr (F x) S + (bas n).repr (G x) S) =
      T (fun x => (bas n).repr (F x) S) + T (fun x => (bas n).repr (G x) S)) :
    coefwise T (fun x => F x + G x) = coefwise T F + coefwise T G := by sorry
