-- Prove2me | Theorems.hex_fd.hex_0f.Thm_GlobalTheory_zpow_cayley_two_eq_one_forall
-- name    : GlobalTheory.zpow_cayley_two_eq_one_forall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:41.78824+00:00
-- url     : https://prove2.me/theorems/fd0f5edf-6c6b-5f42-b93b-111372c4ccbe
-- title:
--   Global Theory: zpow cayley two eq one forall
-- statement:
--   The Global Theory construction uses the zpow cayley two eq one forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCayleyTwoIZpowEqOneForall.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCayleyTwoIZpowEqOneForall.lean#L22-L43

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_9f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCayleyTwoIZpowEqOneForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
open GlobalTheory

theorem GlobalTheory.zpow_cayley_two_eq_one_forall :
    ∀ m : ℤ, (∀ x : ℝ, ((1 + 2 * Complex.I * x) / (1 - 2 * Complex.I * x)) ^ m = 1) → m = 0 := by sorry
