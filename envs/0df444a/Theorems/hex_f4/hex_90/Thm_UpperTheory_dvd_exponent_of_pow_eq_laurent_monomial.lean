-- Prove2me | Theorems.hex_f4.hex_90.Thm_UpperTheory_dvd_exponent_of_pow_eq_laurent_monomial
-- name    : UpperTheory.dvd_exponent_of_pow_eq_laurent_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:30:49.950025+00:00
-- url     : https://prove2.me/theorems/f490fd11-561c-4048-8d93-084fa21824df
-- title:
--   Upper Theory: dvd exponent of pow eq laurent monomial
-- statement:
--   The Upper Theory construction uses the dvd exponent of pow eq laurent monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/DvdExponentOfPowEqLaurentMonomial.lean#L3-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/DvdExponentOfPowEqLaurentMonomial.lean#L3-L25

import Mathlib
import Definitions.hex_00.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_DvdExponentOfPowEqLaurentMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.dvd_exponent_of_pow_eq_laurent_monomial :
    ∀ (q : ℕ) [NeZero q] (O : Type) [CommRing O] [IsLocalRing O] (c : ℕ) (v : (LaurentPolynomial O)ˣ), (v : LaurentPolynomial O) ^ q = LaurentPolynomial.T (c : ℤ) → q ∣ c := by sorry
