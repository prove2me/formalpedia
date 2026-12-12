-- Prove2me | Theorems.hex_df.hex_5b.Thm_QuantumKineticProofreading_T03_total_bound_population_invariance
-- name    : QuantumKineticProofreading.T03_total_bound_population_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:30:56.201783+00:00
-- url     : https://prove2.me/theorems/df5b8f78-9935-5460-9856-1d5ccbc6cb85
-- title:
--   T03 total bound population invariance: T03: Exact stationary total bound population invariance (N=1):
-- statement:
--   T03: Exact stationary total bound population invariance (N=1):
--       Adding the steady-state equations k*p0 - g*p1 - J = 0 and a*k*p0 - g*p2 + J = 0
--       eliminates the internal current J (whether coherent -2*Om*Im(rho_12) or classical m*(p1-p2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T03_total_bound_population_invariance` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L170-L181

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T03_total_bound_population_invariance (k a p0 g p1 p2 J : Int)
    (h1 : k * p0 - g * p1 - J = 0) (h2 : a * k * p0 - g * p2 + J = 0) :
    g * (p1 + p2) = (1 + a) * (k * p0) := by sorry
