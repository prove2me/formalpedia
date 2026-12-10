-- Prove2me | Theorems.hex_e9.hex_a7.Thm_EuclideanMeanWidthCore_directional_width_laws_any_n
-- name    : EuclideanMeanWidthCore.directional_width_laws_any_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:54:05.995922+00:00
-- url     : https://prove2.me/theorems/e9a7a9d9-5b74-5d08-8b5c-8f6646164d48
-- title:
--   Directional width laws any n: Theorem 3 (Universal Nonempty Finite-Set Directional Width Laws: Nonnegativity, Translation
-- statement:
--   Theorem 3 (Universal Nonempty Finite-Set Directional Width Laws: Nonnegativity, Translation
--       Invariance, Positive Homogeneity, and Minkowski-Sum Exact Additivity):
--       For EVERY n, m in Nat, EVERY finite planar sets S : Fin (n+1) -> Z^2 and T : Fin (m+1) -> Z^2,
--       EVERY direction u, translation t, and scale c >= 0:
--       (i)   0 <= dirWidth_u(S).
--       (ii)  dirWidth_u(S + t) = dirWidth_u(S).
--       (iii) dirWidth_u(c * S) = c * dirWidth_u(S).
--       (iv)  Minkowski-sum exact additivity:
--               max_{i,j} <(S_i + T_j), u> - min_{i,j} <(S_i + T_j), u> = dirWidth_u(S) + dirWidth_u(T)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EuclideanMeanWidthCore.directional_width_laws_any_n` from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L372-L445

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.directional_width_laws_any_n (n m : Nat)
    (S : Fin (n + 1) → Int × Int) (T : Fin (m + 1) → Int × Int)
    (u t : Int × Int) (c : Int) (hc : 0 ≤ c) :
    (0 ≤ dirWidth2D n S u) ∧
    (dirWidth2D n (fun i => ((S i).1 + t.1, (S i).2 + t.2)) u = dirWidth2D n S u) ∧
    (dirWidth2D n (fun i => (c * (S i).1, c * (S i).2)) u = c * dirWidth2D n S u) ∧
    (maxFin n (fun i => maxFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) -
     minFin n (fun i => minFin m (fun j => ((S i).1 + (T j).1) * u.1 + ((S i).2 + (T j).2) * u.2)) =
     dirWidth2D n S u + dirWidth2D m T u) := by sorry
