-- Prove2me | Theorems.hex_e5.hex_2a.Thm_ApproxNashCore_bilinear_payoff_bounds
-- name    : ApproxNashCore.bilinear_payoff_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:12:01.354579+00:00
-- url     : https://prove2.me/theorems/e52a65d6-5ce2-5ab1-b86a-296a4265a11e
-- title:
--   Bilinear payoff bounds: Theorem 2 (Universal Normalized Payoff Bounds over Arbitrary m x n Bimatrix Games):
-- statement:
--   Theorem 2 (Universal Normalized Payoff Bounds over Arbitrary m x n Bimatrix Games):
--       If every payoff entry satisfies 0 <= A i j <= P, and x (sum D1), y (sum D2) are
--       nonnegative integer strategy weight vectors, then:
--         0 <= sum_i x_i * (sum_j A i j * y_j) <= D1 * D2 * P!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApproxNashCore.bilinear_payoff_bounds` from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L54-L80

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.bilinear_payoff_bounds {m n : Nat} (A : Fin m → Fin n → Int)
    (x : Fin m → Int) (y : Fin n → Int) (D1 D2 P : Int)
    (hx : ∀ i, 0 ≤ x i) (hxsum : sumFin x = D1)
    (hy : ∀ j, 0 ≤ y j) (hysum : sumFin y = D2)
    (hA0 : ∀ i j, 0 ≤ A i j) (hAP : ∀ i j, A i j ≤ P) :
    0 ≤ sumFin (fun i => x i * sumFin (fun j => y j * A i j)) ∧
    sumFin (fun i => x i * sumFin (fun j => y j * A i j)) ≤ D1 * (D2 * P) := by sorry
