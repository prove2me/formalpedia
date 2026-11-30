-- Prove2me | Theorems.hex_65.hex_1b.Thm_MordellDenominators_prime_dvd_den_of_eq_div
-- name    : MordellDenominators.prime_dvd_den_of_eq_div
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:56:10.607918+00:00
-- url     : https://prove2.me/theorems/651bd1e0-0e9e-4c63-aa9f-7ba77694682d
-- title:
--   If `q = A / B` with a prime `ℓ` dividing `B` but not `A`, then `ℓ` divides
-- statement:
--   If `q = A / B` with a prime `ℓ` dividing `B` but not `A`, then `ℓ` divides
--   the reduced denominator of `q`.
--
--   ```lean
--   theorem MordellDenominators.prime_dvd_den_of_eq_div{q : ℚ} {A B : ℤ} (hB : B ≠ 0)
--       (hq : q = (A : ℚ) / (B : ℚ)) {l : ℕ} (hl : l.Prime)
--       (hlB : (l : ℤ) ∣ B) (hlA : ¬ (l : ℤ) ∣ A) : l ∣ q.den := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/MordellDenominators/Basic.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/MordellDenominators/Basic.lean#L86

-- Thm stub generated from Cryptography/MordellDenominators/Basic.lean
import Mathlib
import Definitions.hex_fa.hex_16.Def_Cryptography_MordellDenominators_Basic

/-!
# Denominators of rational points on Mordell curves `E_N : y² = x³ + N`

This file develops the *denominator theory* of rational points on the Mordell
curve `E_N : y² = x³ + N` (`N : ℤ`), the arithmetic object behind the folklore
conjecture that denominators of multiples of a rational point only involve the
primes of bad reduction `{2, 3} ∪ {p : p ∣ N}`.

Main results.

* `MordellDenominators.den_sq_eq_den_cube` : for any rational point,
  `y.den ^ 2 = x.den ^ 3`.
* `MordellDenominators.exists_den_param` : consequently there is `e ≥ 1` with
  `x.den = e ^ 2` and `y.den = e ^ 3` (the classical `(e², e³)` shape).
* `MordellDenominators.prime_dvd_x_den_iff_dvd_y_den`, `sq_dvd_x_den`,
  `cube_dvd_y_den` : a prime dividing one denominator divides both, to order
  `≥ 2` resp. `≥ 3`; i.e. the point lies in the kernel of reduction there.
* `MordellDenominators.dbl_onCurve` : the duplication formula lands on the
  curve again.
* `MordellDenominators.dvd_den_dblX_of_dvd_den` : the kernel of reduction at
  any prime `ℓ` is stable under duplication — once a prime enters a
  denominator it stays for the whole doubling orbit.

Everything is elementary (no `EllipticCurve` API is needed) and explicit, so
that the counterexamples in `Counterexample.lean` and the infinite family in
`Family.lean` can be checked against these general theorems.
-/

open MordellDenominators

/-! ## Basic definitions -/










/-! ## A divisibility criterion for denominators -/

theorem MordellDenominators.prime_dvd_den_of_eq_div{q : ℚ} {A B : ℤ} (hB : B ≠ 0)
    (hq : q = (A : ℚ) / (B : ℚ)) {l : ℕ} (hl : l.Prime)
    (hlB : (l : ℤ) ∣ B) (hlA : ¬ (l : ℤ) ∣ A) : l ∣ q.den := by sorry
