-- Prove2me | Theorems.hex_dd.hex_da.Thm_DualChowExtensions_evalP_neg
-- name    : DualChowExtensions.evalP_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:08:00.331377+00:00
-- url     : https://prove2.me/theorems/ddda4fcc-b305-55d1-a7f9-acbcddd79fda
-- title:
--   Eval P neg (ARR-2026-4QBJPPCHQF915APP)
-- statement:
--   Formalized theorem `DualChowExtensions.evalP_neg` from **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L315-L322

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.evalP_neg (x : Int) (p : List Int) :
    evalP x (polyNeg p) = -evalP x p := by sorry
