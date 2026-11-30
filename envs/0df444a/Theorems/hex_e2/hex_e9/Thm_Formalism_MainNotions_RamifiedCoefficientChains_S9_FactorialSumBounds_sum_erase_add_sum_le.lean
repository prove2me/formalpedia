-- Prove2me | Theorems.hex_e2.hex_e9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_sum_erase_add_sum_le
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_erase_add_sum_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:37:49.255214+00:00
-- url     : https://prove2.me/theorems/e2e99e2d-5864-50c7-9089-6446647b4dfc
-- title:
--   Factorial Sum Bounds: sum erase add sum le
-- statement:
--   The Factorial Sum Bounds construction uses the sum erase add sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L111-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L111-L209

import Mathlib
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Finset
variable (l : ℕ) [hl : Fact l.Prime]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_erase_add_sum_le (a b S η h : ℕ) (hb : 2 * a + η ≤ b) (hbh : b ≤ h) (S₂ : Finset ℤ)
    (hS₂ : S₂ ⊆ Icc ((b : ℤ) + 1) ((b : ℤ) + S + a) ∪ Icc (1 - (η : ℤ)) ((η : ℤ) + a))
    (j₀ : ℤ) (hj₀ : j₀ ∈ Icc ((b : ℤ) - a + 1) (b : ℤ)) :
    (((∑ j ∈ (Icc ((b : ℤ) - a + 1) (b : ℤ)).erase j₀, padicValInt l (j₀ - j)) +
        ∑ j ∈ S₂, padicValInt l (j₀ - j) : ℕ) : ℝ) ≤
      (3 * (a : ℝ) + S + 2 * η - 1) / ((l : ℝ) - 1) + Real.logb l ((h + η : ℕ) : ℝ) := by sorry
