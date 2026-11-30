-- Prove2me | Theorems.hex_ef.hex_7b.Thm_GlobalTheory_intValuation_of_pow_eq_span
-- name    : GlobalTheory.intValuation_of_pow_eq_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:26.7768+00:00
-- url     : https://prove2.me/theorems/ef7ba345-16bd-434a-a73e-ef54a71610a8
-- title:
--   Global Theory: int Valuation of pow eq span
-- statement:
--   The Global Theory construction uses the int Valuation of pow eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElements.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElements.lean#L25-L40

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory

theorem GlobalTheory.intValuation_of_pow_eq_span {A : Type} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) (P : Ideal A) [hPp : P.IsPrime] (hP : P ≠ ⊥) (k : ℕ) (x : A)
    (hx : P ^ k = Ideal.span {x}) :
    v.intValuation x = if v.asIdeal = P then exp (-(k : ℤ)) else 1 := by sorry
