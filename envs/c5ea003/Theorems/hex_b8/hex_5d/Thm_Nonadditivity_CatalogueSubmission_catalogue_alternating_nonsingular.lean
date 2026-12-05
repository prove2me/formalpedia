-- Prove2me | Theorems.hex_b8.hex_5d.Thm_Nonadditivity_CatalogueSubmission_catalogue_alternating_nonsingular
-- name    : Nonadditivity.CatalogueSubmission.catalogue_alternating_nonsingular
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-04T22:54:27.568179+00:00
-- url     : https://prove2.me/theorems/b85dfa56-c1d4-5bc1-89d6-6a72ddd3047a
-- title:
--   The deterministic catalogue defines a nonsingular alternating matrix
-- statement:
--   For every prime $p$ and every natural $H$, the catalogue matrix on $2H$ coordinates has zero diagonal, is skew-symmetric, and has nonzero determinant over $\mathbb F_p$. Thus the catalogue fixes a nondegenerate alternating form for both channels, including the padding blocks at the end.
-- source:
--   Supplemental catalogue construction, https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogueLayout.lean

import Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
open Nonadditivity.CatalogueSubmission

theorem Nonadditivity.CatalogueSubmission.catalogue_alternating_nonsingular (p H : ℕ) [Fact p.Prime] :
    (∀ i, ambient p H i i = 0) ∧
    (∀ i j, ambient p H i j = -ambient p H j i) ∧
    (ambient p H).det ≠ 0 := by sorry
