-- Prove2me | Theorems.hex_db.hex_66.Thm_ShapiroKaramataAczelVascGeometry_all_N_weighted_cauchy_schwarz_lagrange
-- name    : ShapiroKaramataAczelVascGeometry.all_N_weighted_cauchy_schwarz_lagrange
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:38.130954+00:00
-- url     : https://prove2.me/theorems/db66e18d-f89a-597a-99dd-9d0da3edea85
-- title:
--   All N weighted cauchy schwarz lagrange: **Theorem 4** (`all_N_weighted_cauchy_schwarz_lagrange`):
-- statement:
--   **Theorem 4** (`all_N_weighted_cauchy_schwarz_lagrange`):
--       Universal all-`N` Lagrange-Cauchy-Schwarz identity over `Int`:
--       `(∑ u_i^2)*(∑ v_i^2) - (∑ u_i*v_i)^2 = ∑_{1 ≤ i < j ≤ N} (u_i*v_j - u_j*v_i)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.all_N_weighted_cauchy_schwarz_lagrange` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L212-L239

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.all_N_weighted_cauchy_schwarz_lagrange (u v : Nat → Int) (N : Nat) :
    sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N - (sum1 (fun i => u i * v i) N) ^ 2
      = sumPairs (fun i j => (u i * v j - u j * v i) ^ 2) N ∧
    (sum1 (fun i => u i * v i) N) ^ 2
      ≤ sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N := by sorry
