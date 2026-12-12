-- Prove2me | Theorems.hex_ef.hex_58.Thm_ShapiroKaramataAczelVascGeometry_popoviciu_lorentzian_holder_cubic_sos
-- name    : ShapiroKaramataAczelVascGeometry.popoviciu_lorentzian_holder_cubic_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:44.654452+00:00
-- url     : https://prove2.me/theorems/ef5855c0-4e82-51ad-9cb8-cea79a49cfac
-- title:
--   Popoviciu lorentzian holder cubic sos: **Theorem 17** (`popoviciu_lorentzian_holder_cubic_sos`):
-- statement:
--   **Theorem 17** (`popoviciu_lorentzian_holder_cubic_sos`):
--       Exact Popoviciu (1959) conjugate-exponent `(p = 3, q = 3/2)` Lorentzian-Holder inequality
--       (setting `b_k = y_k^2` so `b_k^(3/2) = y_k^3`): for `0 ≤ a₁ ≤ a₀` and `0 ≤ y₁ ≤ y₀`,
--       `(a₀*y₀^2 - a₁*y₁^2)^3 - (a₀^3 - a₁^3)*(y₀^3 - y₁^3)^2
--        = (a₀*y₁ - a₁*y₀)^2 * (a₀*y₁*(y₀^3 - y₁^3) + a₁*y₀*(y₀^3 - y₁^3) + y₀*y₁*(a₀*y₀^2 - a₁*y₁^2)) ≥ 0`,
--       with exact proportionality biconditional `a₀*y₁ = a₁*y₀` when `0 < a₁, 0 < y₁, y₁ < y₀`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.popoviciu_lorentzian_holder_cubic_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L732-L798

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.popoviciu_lorentzian_holder_cubic_sos (a₀ a₁ y₀ y₁ : Int)
    (ha1 : 0 ≤ a₁) (ha : a₁ ≤ a₀) (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₀) :
    (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2
      = (a₀ * y₁ - a₁ * y₀) ^ 2 *
          (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) ∧
    (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ≤ (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 ∧
    (0 < a₁ → 0 < y₁ → y₁ < y₀ →
      ((a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 = (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ↔ a₀ * y₁ = a₁ * y₀)) := by sorry
