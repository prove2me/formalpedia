-- Prove2me | Theorems.hex_ef.hex_4a.Thm_ExtComplexityCore_nonneg_fact_pos_and_hereditary
-- name    : ExtComplexityCore.nonneg_fact_pos_and_hereditary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:38:23.324713+00:00
-- url     : https://prove2.me/theorems/ef4a6107-cef0-5926-b470-294cb6bd8ea4
-- title:
--   Nonneg fact pos and hereditary: Theorem 1 (Universal Nonnegativity & Submatrix Heredity of Nonnegative Factorizations):
-- statement:
--   Theorem 1 (Universal Nonnegativity & Submatrix Heredity of Nonnegative Factorizations):
--       If S : I -> J -> Int admits a nonnegative factorization of size r, then:
--         (a) S i j >= 0 for ALL i, j; and
--         (b) for ANY index restriction maps phi : I' -> I and psi : J' -> J,
--             the induced submatrix S'(i', j') := S(phi i', psi j') also has HasNonnegFact S' r!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtComplexityCore.nonneg_fact_pos_and_hereditary` from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L41-L59

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.nonneg_fact_pos_and_hereditary {I J I' J' : Type}
    (S : I → J → Int) (r : Nat) (hfact : HasNonnegFact S r)
    (phi : I' → I) (psi : J' → J) :
    (∀ i j, 0 ≤ S i j) ∧ HasNonnegFact (fun i' j' => S (phi i') (psi j')) r := by sorry
