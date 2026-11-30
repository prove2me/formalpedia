-- Prove2me | Theorems.hex_ed.hex_5c.Thm_GlobalTheory_wittVector_dvd_of_coeff_zero_eq_zero
-- name    : GlobalTheory.wittVector_dvd_of_coeff_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:44:19.96196+00:00
-- url     : https://prove2.me/theorems/ed5c8170-f798-4fbf-90a2-64da5834a89a
-- title:
--   Global Theory: witt Vector dvd of coeff zero eq zero
-- statement:
--   The Global Theory construction uses the witt Vector dvd of coeff zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectField.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectField.lean#L7-L18

import Mathlib
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.wittVector_dvd_of_coeff_zero_eq_zero (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [PerfectRing k p] (a : WittVector p k) (ha : a.coeff 0 = 0) :
    (p : WittVector p k) ∣ a := by sorry
