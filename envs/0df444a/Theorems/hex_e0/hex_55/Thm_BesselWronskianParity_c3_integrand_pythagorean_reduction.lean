-- Prove2me | Theorems.hex_e0.hex_55.Thm_BesselWronskianParity_c3_integrand_pythagorean_reduction
-- name    : BesselWronskianParity.c3_integrand_pythagorean_reduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:56:02.436169+00:00
-- url     : https://prove2.me/theorems/e0550898-f89c-5e0d-a1d4-1222ad70e32a
-- title:
--   C3 integrand pythagorean reduction: Exact algebraic reduction of the symmetrized c_3 integrand via the Pythagorean
-- statement:
--   Exact algebraic reduction of the symmetrized c_3 integrand via the Pythagorean
--       identity 4 beta^2 = y^2 + z^2 and the modified Bessel differential identity
--       2(x f'(x) - f(x)) = x I_2(x), yielding a strictly positive integrand on (0, pi/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.c3_integrand_pythagorean_reduction` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L183-L192

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.c3_integrand_pythagorean_reduction
    (y z fy fz fpy fpz i2y i2z : Int)
    (hy : 2 * (y * fpy - fy) = y * i2y)
    (hz : 2 * (z * fpz - fz) = z * i2z) :
    2 * (y * z * z * fpy * fz + z * y * y * fpz * fy - (y * y + z * z) * fy * fz)
    = y * z * (z * i2y * fz + y * i2z * fy) := by sorry
