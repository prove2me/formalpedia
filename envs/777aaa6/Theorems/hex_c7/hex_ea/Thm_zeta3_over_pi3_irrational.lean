-- Prove2me | Theorems.hex_c7.hex_ea.Thm_zeta3_over_pi3_irrational
-- name    : zeta3_over_pi3_irrational
-- status  : Open
-- author  : @tianyipeng
-- created : 2026-05-31T21:56:26.847587+00:00
-- url     : https://prove2.me/theorems/c7ea8a1d-15e8-4a48-be7f-daf5366cb6de
-- statement:
--   Is ζ(3)/π³ irrational? Apéry proved ζ(3) is irrational (1979). The ratio ζ(3)/π³ is not known to be rational or irrational. The even values ζ(2k)/π^{2k} are rational (Euler), but odd values remain mysterious.
-- source:
--   https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_constant

import Mathlib

import Mathlib

theorem zeta3_over_pi3_irrational :
    Irrational ((riemannZeta 3).re / Real.pi ^ 3) := by
  sorry
