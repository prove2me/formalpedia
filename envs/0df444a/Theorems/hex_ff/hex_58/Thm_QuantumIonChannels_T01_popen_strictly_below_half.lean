-- Prove2me | Theorems.hex_ff.hex_58.Thm_QuantumIonChannels_T01_popen_strictly_below_half
-- name    : QuantumIonChannels.T01_popen_strictly_below_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:13:28.22099+00:00
-- url     : https://prove2.me/theorems/ff583e44-12a9-5bcd-9a79-18937c67b8c5
-- title:
--   T01 popen strictly below half: T01: Selectivity-filter denominator W^2 + V^2 = A^2 + A*y + V^2 strictly dominates A*y
-- statement:
--   T01: Selectivity-filter denominator W^2 + V^2 = A^2 + A*y + V^2 strictly dominates A*y
--       for all A >= 1, y >= 1, V : Int, proving 0 < p_open(V) < 1/2 strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T01_popen_strictly_below_half` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L27-L35

theorem QuantumIonChannels.T01_popen_strictly_below_half (A y V : Int) (hA : A ≥ 1) (_hy : y ≥ 1) :
    A * y < A * A + A * y + V * V := by sorry
