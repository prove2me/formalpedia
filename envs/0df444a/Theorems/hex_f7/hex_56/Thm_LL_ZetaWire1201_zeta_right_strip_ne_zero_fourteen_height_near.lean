-- Prove2me | Theorems.hex_f7.hex_56.Thm_LL_ZetaWire1201_zeta_right_strip_ne_zero_fourteen_height_near
-- name    : LL_ZetaWire1201.zeta_right_strip_ne_zero_fourteen_height_near
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:39:05.407443+00:00
-- url     : https://prove2.me/theorems/f7566409-6cbe-51fb-a668-5aa0c6748b9b
-- title:
--   $\zeta(s)\ne0$ for $1/2<\Re s<3/5$, $14<\Im s\le14.13$
-- statement:
--   For every complex $\rho$ with $\tfrac12<\Re\rho<\tfrac35$ and $14<\Im\rho\le 14.13$, $\zeta(\rho)\neq0$.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, book draft, Part I, Section 3.7.3.3, page 86; H. M. Edwards, Riemann's Zeta Function, Section 6.1

import Mathlib

open Complex
open scoped ComplexConjugate

namespace LL_ZetaWire1201
theorem zeta_right_strip_ne_zero_fourteen_height_near {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 3 / 5) (ht0 : 14 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by sorry
end LL_ZetaWire1201
