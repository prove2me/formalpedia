-- Prove2me | Theorems.hex_fc.hex_30.Thm_PauliWeylQuantumRicci_k4_schur_quartic_bernstein
-- name    : PauliWeylQuantumRicci.k4_schur_quartic_bernstein
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:35:15.760321+00:00
-- url     : https://prove2.me/theorems/fc30bccd-c7e7-5cc7-ac9d-f5d299006626
-- title:
--   K4 schur quartic bernstein: Theorem 26 (Exact Bernstein Decomposition of the `K_4` Schur Quartic):
-- statement:
--   Theorem 26 (Exact Bernstein Decomposition of the `K_4` Schur Quartic):
--       `Q(p, q) = 105*(q-p)^4 + 154*p*(q-p)^3 + 140*p^2*(q-p)^2 + 48*p^3*(q-p) + 32*p^4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.k4_schur_quartic_bernstein` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L452-L462

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.k4_schur_quartic_bernstein (p q : Int) :
    k4SchurQuartic p q =
    105 * ((q - p) * (q - p) * (q - p) * (q - p)) +
    154 * p * ((q - p) * (q - p) * (q - p)) +
    140 * (p * p) * ((q - p) * (q - p)) +
    48 * (p * p * p) * (q - p) +
    32 * (p * p * p * p) := by sorry
