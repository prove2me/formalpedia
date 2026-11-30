-- Prove2me | solution 1 for MordellDenominators.prime_dvd_den_of_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T06:22:10.236926+00:00
-- url     : https://prove2.me/submissions/86d95ffe-b713-452d-b8f1-8abf0327ca1e

-- Sol generated from Cryptography/MordellDenominators/Basic.lean
import Mathlib
import Definitions.hex_fa.hex_16.Def_Cryptography_MordellDenominators_Basic
import Theorems.hex_9a.hex_c7.Thm_MordellDenominators_num_mul_den_eq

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



/-! ## The `(e², e³)` shape of denominators -/







/-! ## The duplication formula -/


/-! ## Stability of the kernel of reduction under duplication -/




/-! ## Orbits under duplication -/






open MordellDenominators in
theorem solution{q : ℚ} {A B : ℤ} (hB : B ≠ 0)
    (hq : q = (A : ℚ) / (B : ℚ)) {l : ℕ} (hl : l.Prime)
    (hlB : (l : ℤ) ∣ B) (hlA : ¬ (l : ℤ) ∣ A) : l ∣ q.den := by
  have keyZ : q.num * B = A * (q.den : ℤ) := num_mul_den_eq hB hq
  have hdvd : (l : ℤ) ∣ A * (q.den : ℤ) := by
    rw [← keyZ]; exact Dvd.dvd.mul_left hlB _
  have hlp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlp.dvd_mul.mp hdvd with h | h
  · exact absurd h hlA
  · exact_mod_cast h
