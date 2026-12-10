-- Prove2me | Theorems.hex_ea.hex_9f.Thm_QuantumMolecularMotors_T07_classical_linear_emp_half
-- name    : QuantumMolecularMotors.T07_classical_linear_emp_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:11:19.827123+00:00
-- url     : https://prove2.me/theorems/ea9fd37a-f293-593e-b6d3-abc95b952451
-- title:
--   T07 classical linear emp half: T07: Classical linear-response EMP = 1/2 exact maximization: eta*(1 - eta) <= 1/4 (cleared by 4!)
-- statement:
--   T07: Classical linear-response EMP = 1/2 exact maximization: eta*(1 - eta) <= 1/4 (cleared by 4!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T07_classical_linear_emp_half` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L111-L121

theorem QuantumMolecularMotors.T07_classical_linear_emp_half (e m : Int) :
    4 * e * (m - e) ≤ m * m := by sorry
