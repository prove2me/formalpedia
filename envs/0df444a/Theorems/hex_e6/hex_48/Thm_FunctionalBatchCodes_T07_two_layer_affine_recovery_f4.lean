-- Prove2me | Theorems.hex_e6.hex_48.Thm_FunctionalBatchCodes_T07_two_layer_affine_recovery_f4
-- name    : FunctionalBatchCodes.T07_two_layer_affine_recovery_f4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:12:47.449258+00:00
-- url     : https://prove2.me/theorems/e6487d86-f7c4-535e-92e6-e8045f8705eb
-- title:
--   T07 two layer affine recovery f4: T07: Exact Two-Layer Affine Recovery Identity Over F_4 (Theorem 1 Core!):
-- statement:
--   T07: Exact Two-Layer Affine Recovery Identity Over F_4 (Theorem 1 Core!):
--       For ANY distinct nonzero layer heights alpha, beta in F_4*, ANY c in F_4 \ {0, 1}, and ANY x, y in F_4:
--       Let sigma = (alpha/c)*x + alpha*e and sigma' = (beta/(1+c))*y + beta*e (storing coordinate + height).
--       Then (c/alpha)*sigma + ((1+c)/beta)*sigma' recovers (x + y, 1) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T07_two_layer_affine_recovery_f4` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L82-L98

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T07_two_layer_affine_recovery_f4 :
    ∀ alpha beta c x y : Fin 4,
      alpha ≠ 0 → beta ≠ 0 → alpha ≠ beta → c ≠ 0 → c ≠ 1 →
      let c1 := f4Add 1 c
      let sig_coord := f4Mul (f4Mul alpha (f4Inv c)) x
      let sig_h := alpha
      let sig2_coord := f4Mul (f4Mul beta (f4Inv c1)) y
      let sig2_h := beta
      let coef1 := f4Mul c (f4Inv alpha)
      let coef2 := f4Mul c1 (f4Inv beta)
      f4Add (f4Mul coef1 sig_coord) (f4Mul coef2 sig2_coord) = f4Add x y ∧
      f4Add (f4Mul coef1 sig_h) (f4Mul coef2 sig2_h) = 1 := by sorry
