-- Prove2me | Theorems.hex_ec.hex_d5.Thm_Airr_80HVKY_PermanentCat0Cartier_starTree_poincare_strict_excess
-- name    : Airr_80HVKY.PermanentCat0Cartier.starTree_poincare_strict_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:52:26.612552+00:00
-- url     : https://prove2.me/theorems/ecd50f41-53b0-533c-9c62-99a56ce61d01
-- title:
--   Star Tree poincare strict excess: Theorem 3.1(iii): Strict Non-Euclidean CAT(0) Poincaré Excess on `T_k`:
-- statement:
--   Theorem 3.1(iii): Strict Non-Euclidean CAT(0) Poincaré Excess on `T_k`:
--       Mapping the `k` vertices of `K_k` to the `k` leaves of `T_k` (hub `o` is Cartan barycenter
--       with variance `Var = 1`), the normalized pairwise squared dispersion is `2*(k - 1) / k > 1`
--       for EVERY `k >= 3` (ratio `4/3` on the tripod `T_3`, approaching `2` as `k -> infinity`),
--       strictly exceeding the flat Euclidean constant `1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_80HVKY.PermanentCat0Cartier.starTree_poincare_strict_excess` from `lean/PermanentCat0Cartier.lean` (`ARR-2026-1P70DTZXJ180HVKY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension CAT(0) Hypercube Poincare Inequalities, Non-Euclidean Star Trees, Ring-Level Grassmann-Plucker Identities, and Non-Prime F_{p^r} Cartier Ope", AIRR.SCIENCE record ARR-2026-1P70DTZXJ180HVKY, https://airr.science/papers/ARR-2026-1P70DTZXJ180HVKY/ (DOI: 10.5281/zenodo.24652464) — lean/PermanentCat0Cartier.lean#L208-L214

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem Airr_80HVKY.PermanentCat0Cartier.starTree_poincare_strict_excess (k : Int) (hk : 3 ≤ k) :
    k < 2 * (k - 1) ∧ 2 * (k - 1) < 2 * k := by sorry
