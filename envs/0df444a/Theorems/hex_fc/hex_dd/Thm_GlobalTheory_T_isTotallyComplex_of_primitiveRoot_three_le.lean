-- Prove2me | Theorems.hex_fc.hex_dd.Thm_GlobalTheory_T_isTotallyComplex_of_primitiveRoot_three_le
-- name    : GlobalTheory.T.isTotallyComplex_of_primitiveRoot_three_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:37.731955+00:00
-- url     : https://prove2.me/theorems/fcdd5175-9ded-4007-be2b-058cab32b5d0
-- title:
--   T: is Totally Complex of primitive Root three le
-- statement:
--   The T construction uses the is Totally Complex of primitive Root three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTotallyComplexOfPrimitiveRootThreeLeStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTotallyComplexOfPrimitiveRootThreeLeStatement.lean#L6-L8

import Mathlib
import Definitions.hex_01.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLe
import Mathlib
import Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTotallyComplex_of_primitiveRoot_three_le : ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (m : ℕ), IsPrimitiveRoot ζ m → 3 ≤ m →
    NumberField.IsTotallyComplex K := by sorry
