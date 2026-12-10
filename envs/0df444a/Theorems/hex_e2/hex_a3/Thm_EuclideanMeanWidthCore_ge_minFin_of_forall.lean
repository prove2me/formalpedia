-- Prove2me | Theorems.hex_e2.hex_a3.Thm_EuclideanMeanWidthCore_ge_minFin_of_forall
-- name    : EuclideanMeanWidthCore.ge_minFin_of_forall
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:48.070768+00:00
-- url     : https://prove2.me/theorems/e2a32027-30eb-570a-9364-6783f87293f9
-- title:
--   Ge min Fin of forall (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.ge_minFin_of_forall` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L357-L365

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.ge_minFin_of_forall (n : Nat) (f : Fin (n + 1) → Int) (B : Int) (h : ∀ i, B ≤ f i) :
    B ≤ minFin n f := by sorry
