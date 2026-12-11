-- Prove2me | Theorems.hex_e7.hex_35.Thm_QuantumCoherenceGeometry_dio_odd_d_parity_ceiling_core
-- name    : QuantumCoherenceGeometry.dio_odd_d_parity_ceiling_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:20:25.743471+00:00
-- url     : https://prove2.me/theorems/e7356abf-2776-5e72-a197-05d19d60ef7e
-- title:
--   Dio odd d parity ceiling core: Theorem 2 (Thm 2.1a): Odd-d DIO parity ceiling core: when diag(H_tilde) = 0,
-- statement:
--   Theorem 2 (Thm 2.1a): Odd-d DIO parity ceiling core: when diag(H_tilde) = 0,
--       ||H_tilde||_F^2 <= d - 1, so (1 - sum m_a^2)*(d - 1) <= (d - 1)^2 / d
--       (cleared: (Z^2 - S)*d*(d - 1) <= (d - 1)^2 * Z^2), strictly below d - 1
--       for every d >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.dio_odd_d_parity_ceiling_core` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L47-L59

theorem QuantumCoherenceGeometry.dio_odd_d_parity_ceiling_core (d Z S : Int)
    (hd : 3 ≤ d) (hcs : Z * Z ≤ d * S) :
    (Z * Z - S) * d * (d - 1) ≤ (d - 1) * (d - 1) * (Z * Z) ∧
    (d - 1) * (d - 1) < d * (d - 1) := by sorry
