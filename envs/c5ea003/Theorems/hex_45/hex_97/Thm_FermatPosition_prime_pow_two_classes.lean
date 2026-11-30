-- Prove2me | Theorems.hex_45.hex_97.Thm_FermatPosition_prime_pow_two_classes
-- name    : FermatPosition.prime_pow_two_classes
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T22:29:06.165231+00:00
-- url     : https://prove2.me/theorems/4597616d-c6ee-46f2-9b3f-e78d45f01f2b
-- title:
--   Prime powers behave like primes.
-- statement:
--   **Prime powers behave like primes.**  For an odd prime `p` not dividing `N`, any two
--   positions at which `p^k` divides the sieve value are either congruent modulo `p^k` or
--   *conjugate*, `x + y + 2b ≡ 0`.  The lifting is exact: no extra solutions appear at higher
--   prime powers, so the positions with `p^k ∣ v(j)` still form at most two residue classes
--   mod `p^k` and are exactly equidistributed at that scale.
--
--   ```lean
--   theorem FermatPosition.prime_pow_two_classes{p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {b N x y : ℤ}
--       (hk : 1 ≤ k) (hN : ¬ ((p : ℤ) ∣ N))
--       (hx : ((p : ℤ) ^ k) ∣ sieveVal b N x) (hy : ((p : ℤ) ^ k) ∣ sieveVal b N y) :
--       ((p : ℤ) ^ k) ∣ (x - y) ∨ ((p : ℤ) ^ k) ∣ (x + y + 2 * b) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `NumberTheory/FermatPositionGeometry.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/NumberTheory/FermatPositionGeometry.lean#L235

-- Thm stub generated from NumberTheory/FermatPositionGeometry.lean
import Mathlib
import Definitions.hex_2d.hex_ba.Def_NumberTheory_FermatPositionGeometry
/-
# Positional geometry of the Fermat / quadratic-sieve polynomial

For a modulus `N` and a base `b` (in practice `b = ⌈√N⌉`) the *sieve polynomial* is

    `sieveVal b N j = (b + j)^2 - N`,

and a *hit* at position `j` is a position at which `sieveVal b N j` is `B`-smooth.
Empirically (paper 228 / exp 578, replicated here in `evidence/`) hits cluster toward
small `j`.  The question is whether this is *only* the magnitude decay of `sieveVal`
(the polynomial is increasing in `j`) or whether there is genuine *positional*
arithmetic structure.

This file isolates the arithmetic, magnitude-free content of the question.

Main results.

* `sieveVal_sub_base` / `sieveVal_strictMonoOn` : the exact expansion
  `v(j) - v(0) = j (j + 2b)` and strict monotonicity in `j ≥ 0`.
* `gcd_position_law` : `gcd (j, v(j)) = gcd (j, v(0))` — the **position–gcd law**.
  Position `j` and the *fixed* integer `v(0)` determine the guaranteed common factor;
  in particular `j ∣ v(j) ↔ j ∣ v(0)`.
* `smooth_iff_cofactor_smooth` : the guaranteed factor `g = gcd (j, v(0))` may be
  divided out for free when `g < B`, so the smoothness test at position `j` only
  concerns the cofactor `v(j)/g`.  This is an *arithmetic* enrichment that is
  invisible to `|v(j)|`: a genuinely beyond-magnitude carrier.
* `window_card_eq_zmod`, `window_card_indep_of_start` : a general equidistribution
  device.  Any position predicate that factors through `ZMod T` has exactly the same
  count in every window of `T` consecutive positions.
* `prime_hit_positions_card_le_two` and `prime_window_card_indep` : for a prime `p`
  the positions with `p ∣ v(j)` form at most two residue classes mod `p` and are
  **exactly equidistributed**: no single small prime can produce a small-`j` excess.
* `gcd_carrier_window_card_indep` : the gcd-carrier of `smooth_iff_cofactor_smooth`
  is *itself* exactly equidistributed in position (period `|v(0)|`).  Hence the
  carrier is real but **cannot** be the source of a small-`j` excess.
* `sizeClass_ordConnected` and `cell_collapse` : the confound-analysis theorems.
  Because `v` is strictly monotone, every magnitude class is an *interval of
  positions*, and a magnitude cell of width a factor `2` confines positions to a
  window `j₂ ≤ 2 j₁ + 2 + j₁²/b`.  Stratifying by `|v|` therefore cannot decorrelate
  position from magnitude within a single `N`.
-/

open FermatPosition

open Finset

/-! ## The sieve polynomial -/





/-! ## The position–gcd law -/



/-! ## The gcd carrier: a beyond-magnitude smoothness enrichment -/



/-! ## Equidistribution device -/



/-! ## No single prime can create a small-`j` excess -/

theorem FermatPosition.prime_pow_two_classes{p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {b N x y : ℤ}
    (hk : 1 ≤ k) (hN : ¬ ((p : ℤ) ∣ N))
    (hx : ((p : ℤ) ^ k) ∣ sieveVal b N x) (hy : ((p : ℤ) ^ k) ∣ sieveVal b N y) :
    ((p : ℤ) ^ k) ∣ (x - y) ∨ ((p : ℤ) ^ k) ∣ (x + y + 2 * b) := by sorry
