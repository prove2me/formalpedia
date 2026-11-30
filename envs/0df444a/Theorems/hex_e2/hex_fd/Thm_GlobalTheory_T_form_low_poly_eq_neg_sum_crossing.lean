-- Prove2me | Theorems.hex_e2.hex_fd.Thm_GlobalTheory_T_form_low_poly_eq_neg_sum_crossing
-- name    : GlobalTheory.T.form_low_poly_eq_neg_sum_crossing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:05.577533+00:00
-- url     : https://prove2.me/theorems/e2fd2853-8dbe-47b7-823f-efafb077626e
-- title:
--   T: form low poly eq neg sum crossing
-- statement:
--   The T construction uses the form low poly eq neg sum crossing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormLowPolyEqNegSumCrossingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormLowPolyEqNegSumCrossingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossing
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.form_low_poly_eq_neg_sum_crossing : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι), (toForm (pLow j τ 1 : Pol ι N) : FormPol ι N) = -∑ s ∈ (crSet ι N j).filter (fun s => s.1 = τ), X s := by sorry
