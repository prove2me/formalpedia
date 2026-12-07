-- Prove2me | Theorems.hex_f8.hex_0d.Thm_GlobalTheory_T_isForm_smul_del_smul
-- name    : GlobalTheory.T.isForm_smul_del_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:40.975499+00:00
-- url     : https://prove2.me/theorems/f80d4cc8-afe7-5a1c-b50f-585d98e13f93
-- title:
--   T: is Form smul del smul
-- statement:
--   The T construction uses the is Form smul del smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormSmulDelSmulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormSmulDelSmulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormSmulDelSmul
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_36.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormSmulDelSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isForm_smul_del_smul : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (c : ℂ) (α : A.Fld), A.IsForm α → A.IsForm (c • α) ∧ A.del (c • α) = c • A.del α := by sorry
