-- Prove2me | Theorems.hex_fa.hex_8b.Thm_PvsNP_signed_affine_digits_preserve_a_finite_carry_range
-- name    : PvsNP.signed_affine_digits_preserve_a_finite_carry_range
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:08.805501+00:00
-- url     : https://prove2.me/theorems/fa8bd6ba-ea60-54e9-85dc-2a88122e9c9e
-- title:
--   Signed affine address digits use a bounded carry table
-- statement:
--   For a fixed signed slope, a radix digit update preserves the integer carry interval from the smaller of zero and the slope to the larger. The interval has exactly one more member than the absolute slope. The emitted address digits give the affine value modulo the radix width.
-- source:
--   Signed Euclidean carry propagation for digit-indexed transport paths.

import Definitions.hex_d7.hex_33.Def_PvsNP_AffineTransportInterfaces

theorem PvsNP.signed_affine_digits_preserve_a_finite_carry_range (base slope : ℤ) (positive : 0 < base) :
    (Finset.Icc (min 0 slope) (max 0 slope)).card = slope.natAbs + 1 ∧
    (∀ t b carry : ℤ, (0 ≤ t ∧ t < base) → (0 ≤ b ∧ b < base) →
      (min 0 slope ≤ carry ∧ carry ≤ max 0 slope) →
      min 0 slope ≤ (b + slope * t + carry) / base ∧
        (b + slope * t + carry) / base ≤ max 0 slope) ∧
    (∀ (tape : List (ℤ × ℤ)) (carry : ℤ),
      PvsNP.AffineTransportDigits.value base
        ((PvsNP.AffineTransportDigits.digits base slope tape carry).2.map Prod.snd) =
      (PvsNP.AffineTransportDigits.value base (tape.map Prod.snd) +
        slope * PvsNP.AffineTransportDigits.value base (tape.map Prod.fst) + carry) %
        base ^ tape.length) := by sorry
