-- Prove2me | Theorems.hex_ef.hex_8d.Thm_WeightedHermitianSquareEnergy_star_clique_quotient_eigenvalues
-- name    : WeightedHermitianSquareEnergy.star_clique_quotient_eigenvalues
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:51:14.841929+00:00
-- url     : https://prove2.me/theorems/ef8d2102-0588-52bd-9725-83f1eedf5503
-- title:
--   Star clique quotient eigenvalues: Exact 2x2 quotient block characteristic polynomial identity for `K_{m^4 + 1}(1, m/(m^2+1))`:
-- statement:
--   Exact 2x2 quotient block characteristic polynomial identity for `K_{m^4 + 1}(1, m/(m^2+1))`:
--       the quotient matrix `[[0, m^2], [m^2, (m^4 - 1) m / (m^2 + 1)]]` has exact
--       trace `m^3 - m = m^3 + (-m)` and exact determinant `-m^4 = (m^3) * (-m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedHermitianSquareEnergy.star_clique_quotient_eigenvalues` from `src/lean/WeightedHermitianSquareEnergyCore.lean` (`ARR-2026-5FEY5KS48Z86RRND`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Sharp Spanning-Tree and Doubly Nonnegative Bounds for Weighted Hermitian Square Energy", AIRR.SCIENCE record ARR-2026-5FEY5KS48Z86RRND, https://airr.science/papers/ARR-2026-5FEY5KS48Z86RRND/ (DOI: 10.5281/zenodo.24731638) — src/lean/WeightedHermitianSquareEnergyCore.lean#L107-L115

theorem WeightedHermitianSquareEnergy.star_clique_quotient_eigenvalues (m : Int) :
    (m * m * m) + (-m) = m * m * m - m ∧
    (m * m * m) * (-m) = -(m * m * m * m) := by sorry
