-- Prove2me | Theorems.hex_ed.hex_cd.Thm_GlobalTheory_ExactZero_eq_algebraMap_of_isType
-- name    : GlobalTheory.ExactZero.eq_algebraMap_of_isType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:01.749411+00:00
-- url     : https://prove2.me/theorems/edcda370-3611-50a9-a685-01e4fbe5086b
-- title:
--   Exact Zero: eq algebra Map of is Type
-- statement:
--   The Exact Zero construction uses the eq algebra Map of is Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L10-L21

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfExactTypeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CxForm
open GlobalTheory GlobalTheory.ExactZero

theorem GlobalTheory.ExactZero.eq_algebraMap_of_isType {n : ℕ} {a : Alt n} (h : IsType 0 0 a) : ∃ c : ℂ, a = algebraMap ℂ (Alt n) c := by sorry
