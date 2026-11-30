-- Prove2me | Theorems.hex_dd.hex_b4.Thm_UpperTheory_two_pow_dvd_sub_or_add_one_of_odd_addOrderOf_hP
-- name    : UpperTheory.two_pow_dvd_sub_or_add_one_of_odd_addOrderOf_hP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:15.826471+00:00
-- url     : https://prove2.me/theorems/ddb4297e-6d35-50ea-a464-a17ae62b7d53
-- title:
--   Upper Theory: two pow dvd sub or add one of odd add Order Of h P
-- statement:
--   The Upper Theory construction uses the two pow dvd sub or add one of odd add Order Of h P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/TwoPowDvdSubOrAddOneOfOddAddOrderOfHP.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/TwoPowDvdSubOrAddOneOfOddAddOrderOfHP.lean#L13-L46

import Mathlib
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_67.hex_9e.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_FrobHOrder
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical

theorem UpperTheory.two_pow_dvd_sub_or_add_one_of_odd_addOrderOf_hP :
    ∀ (D : D7) (p : ℕ), p.Prime → IsResidueClassZero D p → Odd (addOrderOf (hP D p)) →
    ((2 ^ (D.R.e + 2) : ℤ) ∣ (p : ℤ) - 1 ∨ (2 ^ (D.R.e + 2) : ℤ) ∣ (p : ℤ) + 1) ∧ 2 ^ (D.R.e + 2) ≤ p + 1 := by sorry
