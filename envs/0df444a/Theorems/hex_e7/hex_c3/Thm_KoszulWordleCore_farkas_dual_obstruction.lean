-- Prove2me | Theorems.hex_e7.hex_c3.Thm_KoszulWordleCore_farkas_dual_obstruction
-- name    : KoszulWordleCore.farkas_dual_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:09:02.753531+00:00
-- url     : https://prove2.me/theorems/e7c3e719-4070-5462-bf1c-21dfc60785ac
-- title:
--   Farkas dual obstruction: Theorem 4 (Universal Farkas Dual Linear-Image Obstruction):
-- statement:
--   Theorem 4 (Universal Farkas Dual Linear-Image Obstruction):
--       For ANY dimensions m, k : Nat, matrix A : Fin m -> Fin k -> Int, target z : Fin m -> Int,
--       and dual witness w : Fin m -> Int:
--       if w^T A = 0 (for every column j) and w^T z != 0, then NO vector x : Fin k -> Int
--       satisfies A * x = z!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KoszulWordleCore.farkas_dual_obstruction` from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L198-L224

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.farkas_dual_obstruction {m k : Nat}
    (A : Fin m → Fin k → Int) (z w : Fin m → Int)
    (hker : ∀ j : Fin k, sumFinInt (fun i : Fin m => w i * A i j) = 0)
    (hsep : sumFinInt (fun i : Fin m => w i * z i) ≠ 0) :
    ¬ ∃ x : Fin k → Int, ∀ i : Fin m, sumFinInt (fun j : Fin k => A i j * x j) = z i := by sorry
