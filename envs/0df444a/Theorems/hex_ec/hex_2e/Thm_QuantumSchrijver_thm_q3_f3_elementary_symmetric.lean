-- Prove2me | Theorems.hex_ec.hex_2e.Thm_QuantumSchrijver_thm_q3_f3_elementary_symmetric
-- name    : QuantumSchrijver.thm_q3_f3_elementary_symmetric
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:41:35.944739+00:00
-- url     : https://prove2.me/theorems/ec2ebc9e-8079-5e98-a625-adfe4c5560eb
-- title:
--   Thm q3 f3 elementary symmetric (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_q3_f3_elementary_symmetric` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L347-L365

theorem QuantumSchrijver.thm_q3_f3_elementary_symmetric (a b c S : Int) (hsum : a + b + c = S) :
    4 * (a * (a * a) + b * (b * b) + c * (c * c)) - 3 * (S * (a * a + b * b + c * c)) + S * (S * S) =
      2 * (S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 6 * (a * (b * c))) := by sorry
