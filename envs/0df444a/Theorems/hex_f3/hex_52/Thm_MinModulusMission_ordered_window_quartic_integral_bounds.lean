-- Prove2me | Theorems.hex_f3.hex_52.Thm_MinModulusMission_ordered_window_quartic_integral_bounds
-- name    : MinModulusMission.ordered_window_quartic_integral_bounds
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T17:27:26.344981+00:00
-- url     : https://prove2.me/theorems/f352467d-2f89-4710-83fe-d19813e59801
-- title:
--   Quartic-exponential bounds for the ordered-window set-pair certificate
-- statement:
--   For a real parameter $s$, define
--
--   $$I_0(s)=2\int_0^{1/2}\exp\!\left(-\frac{11}{18}s u^4\right)\,du,\qquad I_2(s)=2\int_0^{1/2}u^2\exp\!\left(-\frac{11}{18}s u^4\right)\,du.$$
--
--   The following two bounds hold over their entire indicated real domains:
--
--   $$I_0(s)+\left(\frac5{12}+\frac{s}{3}\right)I_2(s)\ge\frac{397}{384}\quad(s\ge0),$$
--
--   $$I_0(s)+\frac{s}{4}I_2(s)\ge\frac{397}{384}\quad(s\ge4).$$
--
--   These are the positive-excess and zero-excess analytic estimates in the ordered-window certificate for the crossing set-pair inequality (Lemma B) in the min-modulus mission. They replace the numerical interval verification for those two estimates. The excess-minus-one case and the passage from set-pair events to these integrals are separate statements.
-- source:
--   Analytic inequalities phi1 and phi0 (unpublished notes on escaping paths). New elementary proof, 2026-10-15.

import Mathlib

theorem MinModulusMission.ordered_window_quartic_integral_bounds :
    let J0 : ℝ → ℝ := fun s =>
      2 * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-((11 / 18 : ℝ) * s * u ^ 4))
    let J2 : ℝ → ℝ := fun s =>
      2 * ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 * Real.exp (-((11 / 18 : ℝ) * s * u ^ 4))
    (∀ s : ℝ, 0 ≤ s → (397 / 384 : ℝ) ≤ J0 s + (5 / 12 + s / 3) * J2 s) ∧
    (∀ s : ℝ, 4 ≤ s → (397 / 384 : ℝ) ≤ J0 s + s / 4 * J2 s) := by sorry
