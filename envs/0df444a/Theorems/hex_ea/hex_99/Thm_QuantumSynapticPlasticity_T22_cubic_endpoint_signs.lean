-- Prove2me | Theorems.hex_ea.hex_99.Thm_QuantumSynapticPlasticity_T22_cubic_endpoint_signs
-- name    : QuantumSynapticPlasticity.T22_cubic_endpoint_signs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:45:23.241049+00:00
-- url     : https://prove2.me/theorems/ea9913a3-afa8-57ca-9d85-b18823c61509
-- title:
--   T22 cubic endpoint signs: T22: Exact equilibrium cubic sign at endpoints (a = alpha/2 > 0, gp > 0, w != 0):
-- statement:
--   T22: Exact equilibrium cubic sign at endpoints (a = alpha/2 > 0, gp > 0, w != 0):
--       Q(0) = a * gp > 0 and Q(1) = -w^2 < 0 (guaranteeing a root in (0, 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T22_cubic_endpoint_signs` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L301-L307

theorem QuantumSynapticPlasticity.T22_cubic_endpoint_signs (a gp w : Int) (ha : 0 < a) (hgp : 0 < gp) (hw : w ≠ 0) :
    0 < a * gp ∧ -(w * w) < 0 := by sorry
