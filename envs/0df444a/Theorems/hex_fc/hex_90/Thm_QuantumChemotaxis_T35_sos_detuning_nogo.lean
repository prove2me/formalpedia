-- Prove2me | Theorems.hex_fc.hex_90.Thm_QuantumChemotaxis_T35_sos_detuning_nogo
-- name    : QuantumChemotaxis.T35_sos_detuning_nogo
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:57:37.991653+00:00
-- url     : https://prove2.me/theorems/fc901201-f7c5-5e64-b168-0bfe6e72bfc3
-- title:
--   T35 sos detuning nogo: T35: Exact Sum-of-Squares detuning certificate: A^3 - 2*A^2 + A + 2 = A*(A - 1)^2 + 2 > 0 for all A >= 0
-- statement:
--   T35: Exact Sum-of-Squares detuning certificate: A^3 - 2*A^2 + A + 2 = A*(A - 1)^2 + 2 > 0 for all A >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChemotaxis.T35_sos_detuning_nogo` from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L552-L567

theorem QuantumChemotaxis.T35_sos_detuning_nogo (A : Int) (hA : 0 ≤ A) :
    A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 ∧
    0 < A * (A * A) - 2 * (A * A) + A + 2 := by sorry
