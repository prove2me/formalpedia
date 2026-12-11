-- Prove2me | Theorems.hex_e6.hex_29.Thm_WignerMomentMagic_T04_deg1_hankel_quadratic_expansion
-- name    : WignerMomentMagic.T04_deg1_hankel_quadratic_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:46:32.395222+00:00
-- url     : https://prove2.me/theorems/e629cf32-bfd8-5953-8c03-9b7c80992ca8
-- title:
--   T04 deg1 hankel quadratic expansion: T04: Exact degree-1 Hankel-SOS expansion: sum_u x_u * (a + b*x_u)^2 = a^2*S1 + 2*a*b*S2 + b^2*S3
-- statement:
--   T04: Exact degree-1 Hankel-SOS expansion: sum_u x_u * (a + b*x_u)^2 = a^2*S1 + 2*a*b*S2 + b^2*S3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WignerMomentMagic.T04_deg1_hankel_quadratic_expansion` from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L118-L146

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T04_deg1_hankel_quadratic_expansion (a b : Int) (xs : List Int) :
    sumXPolySq [a, b] xs =
      a * a * sumPow 1 xs + 2 * a * b * sumPow 2 xs + b * b * sumPow 3 xs := by sorry
