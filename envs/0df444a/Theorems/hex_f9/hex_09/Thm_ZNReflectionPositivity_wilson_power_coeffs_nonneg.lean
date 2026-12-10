-- Prove2me | Theorems.hex_f9.hex_09.Thm_ZNReflectionPositivity_wilson_power_coeffs_nonneg
-- name    : ZNReflectionPositivity.wilson_power_coeffs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:07.387277+00:00
-- url     : https://prove2.me/theorems/f9099b62-4e27-5329-be05-dd808eeefd84
-- title:
--   Wilson power coeffs nonneg: Theorem 5 (All-N Non-Negative Wilson Character Cone):
-- statement:
--   Theorem 5 (All-N Non-Negative Wilson Character Cone):
--       For EVERY N >= 1, EVERY Taylor degree d >= 0, and EVERY character mode m in Z_N,
--       the integer coefficient of chi_m in (chi_1 + chi_{-1})^d = (2 cos(2pi k/N))^d is >= 0.
--       Hence for all beta >= 0, the Z_N Wilson weight exp(beta cos(2pi k/N)) has all
--       Fourier coefficients >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.wilson_power_coeffs_nonneg` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L213-L229

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.wilson_power_coeffs_nonneg (N d : Nat) (m : Fin N) :
    0 ≤ wilsonPowerCoeffs N d m := by sorry
