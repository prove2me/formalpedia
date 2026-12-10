-- Prove2me | Theorems.hex_e5.hex_ef.Thm_BrauerEPRMatching_even_clique_casimir_exact
-- name    : BrauerEPRMatching.even_clique_casimir_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:49:23.61114+00:00
-- url     : https://prove2.me/theorems/e5ef927c-f38b-5af6-9576-0657967d75e7
-- title:
--   Even clique casimir exact: T08: Exact even clique K_{2r} Casimir formula: 2*C(2r,2) + 2r(d-1) = 2*(r(2r-1) + (d-1)r)
-- statement:
--   T08: Exact even clique K_{2r} Casimir formula: 2*C(2r,2) + 2r(d-1) = 2*(r(2r-1) + (d-1)r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.even_clique_casimir_exact` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L98-L103

theorem BrauerEPRMatching.even_clique_casimir_exact (r d : Int) :
    2 * (r * (2 * r - 1)) + 2 * r * (d - 1) = 2 * (r * (2 * r - 1) + (d - 1) * r) := by sorry
