-- Prove2me | Theorems.hex_dd.hex_8b.Thm_LevelStatements_Ln03_isPrimitiveRoot_pow_eq_pow_iff_zmod_eq
-- name    : LevelStatements.Ln03.isPrimitiveRoot_pow_eq_pow_iff_zmod_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:57.460902+00:00
-- url     : https://prove2.me/theorems/dd8ba275-9a3d-4acc-8d8c-b9a79297c803
-- title:
--   Ln03: is Primitive Root pow eq pow iff zmod eq
-- statement:
--   The Ln03 construction uses the is Primitive Root pow eq pow iff zmod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L134-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L134-L144

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]

theorem LevelStatements.Ln03.isPrimitiveRoot_pow_eq_pow_iff_zmod_eq {N : ℕ} [NeZero N] {ξ : LL} (hξ : IsPrimitiveRoot ξ N) (a b : ℕ) :
    ξ ^ a = ξ ^ b ↔ (a : ZMod N) = b := by sorry
