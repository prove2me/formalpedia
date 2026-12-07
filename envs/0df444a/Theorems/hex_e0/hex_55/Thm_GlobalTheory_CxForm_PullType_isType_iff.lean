-- Prove2me | Theorems.hex_e0.hex_55.Thm_GlobalTheory_CxForm_PullType_isType_iff
-- name    : GlobalTheory.CxForm.PullType.isType_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:18:36.130675+00:00
-- url     : https://prove2.me/theorems/e05504d2-d6cb-549b-982b-7cbccb222ea7
-- title:
--   Pull Type: is Type iff
-- statement:
--   The Pull Type construction uses the is Type iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesFormType.lean#L51-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesFormType.lean#L51-L69

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_ee.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormType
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
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullType
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullType.isType_iff (p q : ℕ) (α : Alt n) :
    IsType p q α ↔ scale n 2 1 α = (2 : ℂ) ^ p • α ∧ scale n 1 2 α = (2 : ℂ) ^ q • α := by sorry
