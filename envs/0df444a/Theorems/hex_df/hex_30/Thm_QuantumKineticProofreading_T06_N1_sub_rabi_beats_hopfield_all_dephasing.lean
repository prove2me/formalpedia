-- Prove2me | Theorems.hex_df.hex_30.Thm_QuantumKineticProofreading_T06_N1_sub_rabi_beats_hopfield_all_dephasing
-- name    : QuantumKineticProofreading.T06_N1_sub_rabi_beats_hopfield_all_dephasing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:31:54.982612+00:00
-- url     : https://prove2.me/theorems/df30d748-9a55-56a3-93f9-190985bb2420
-- title:
--   T06 N1 sub rabi beats hopfield all dephasing: T06: Sub-Rabi Universal Quantum Advantage (ALL finite dephasing gphi >= 0):
-- statement:
--   T06: Sub-Rabi Universal Quantum Advantage (ALL finite dephasing gphi >= 0):
--       If 0 < p < q and 4*Om^2*p < q*g^2, then eta_Q^(1)(a=0) < f^2 strictly for ALL gphi >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T06_N1_sub_rabi_beats_hopfield_all_dephasing` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L224-L237

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T06_N1_sub_rabi_beats_hopfield_all_dephasing (p q Om g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hrabi : 4 * (Om * Om) * p < q * (g * g)) :
    q * q * n1DrivenNum p Om g gphi < p * p * n1DrivenDen p q Om g gphi := by sorry
