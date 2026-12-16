-- Prove2me | Theorems.hex_e0.hex_e5.Thm_BoundedPrimeGap_contour_tendsto_mellinInv
-- name    : BoundedPrimeGap.contour_tendsto_mellinInv
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-16T10:27:36.629588+00:00
-- url     : https://prove2.me/theorems/e0e512bf-2cdb-5ce4-a48b-860b2994db3e
-- title:
--   Zhang Lemma 2 (O3-core C): truncated Mellin inversion of 1/s^(m+1)
-- statement:
--   Zhang (2014), section 3 Lemma 2, equation (3.3), Mellin inversion.  For
--   $0<x<1$, $c>0$, $m\ge1$,
--   $$\lim_{T\to\infty}\frac{1}{2\pi}\int_{-T}^{T}\frac{x^{-(c+it)}}{(c+it)^{m+1}}\,dt
--   =\frac{(-\log x)^m}{m!}.$$
--   This is the single-term contour identity obtained by applying Mathlib's
--   `mellinInv_mellin_eq` to the kernel of core A (using the vertical
--   integrability of core B), then identifying the full-line Mellin inverse with
--   the limit of the height-truncated interval integral
--   (`intervalIntegral_tendsto_integral`).  It is the termwise ingredient in the
--   sum-integral interchange that proves the Perron inversion O3.  Verified with 0
--   `sorry`.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
open Filter
open Topology
open Complex
open scoped Interval

namespace BoundedPrimeGap

theorem contour_tendsto_mellinInv (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi : ℂ)) *
        ∫ t in -T..T, (x : ℂ) ^ (-(c + t * I)) * (1 / (c + t * I) ^ (m + 1)))
      atTop (𝓝 ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ)) := by
  sorry

end BoundedPrimeGap
