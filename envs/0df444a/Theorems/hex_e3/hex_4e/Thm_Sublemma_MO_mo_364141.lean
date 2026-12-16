-- Prove2me | Theorems.hex_e3.hex_4e.Thm_Sublemma_MO_mo_364141
-- name    : Sublemma.MO.mo_364141
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:45.755877+00:00
-- url     : https://prove2.me/theorems/e34e9aec-7bd5-5799-8b61-256dbf85f65a
-- title:
--   A lower bound on the constant in a nested integral inequality
-- statement:
--   If a real number $C$ satisfies
--
--   $$
--   4\int_0^1\frac{(\int_0^\rho r\,dr)^2}{\rho}\,d\rho+\left(\int_0^1 r\,dr\right)^2\le C\int_0^1 r\,dr,
--   $$
--
--   then $C\ge1$.
-- source:
--   https://mathoverflow.net/questions/364141

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_364141 : ∀ C : ℝ,
    4 * (∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) +
      (∫ r : ℝ in 0..1, r) ^ 2 ≤ C * (∫ r : ℝ in 0..1, r) → 1 ≤ C := by sorry
end Sublemma.MO
