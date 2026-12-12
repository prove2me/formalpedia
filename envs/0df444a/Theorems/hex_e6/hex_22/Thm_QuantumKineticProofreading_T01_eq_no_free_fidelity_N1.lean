-- Prove2me | Theorems.hex_e6.hex_22.Thm_QuantumKineticProofreading_T01_eq_no_free_fidelity_N1
-- name    : QuantumKineticProofreading.T01_eq_no_free_fidelity_N1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:30:38.778931+00:00
-- url     : https://prove2.me/theorems/e62281de-501a-5a0e-a9c2-0b2a7f06c35e
-- title:
--   T01 eq no free fidelity N1: T01: Equilibrium No-Free-Fidelity Theorem for N=1 (a = 1):
-- statement:
--   T01: Equilibrium No-Free-Fidelity Theorem for N=1 (a = 1):
--       eta_Q^(1)(f, Om, g, gphi, 1) = f identically for all Om, g, gphi.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T01_eq_no_free_fidelity_N1` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L144-L159

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T01_eq_no_free_fidelity_N1 (f Om g gphi : Int) :
    n1Num f Om g gphi 1 = f * n1Den f Om g gphi 1 := by sorry
