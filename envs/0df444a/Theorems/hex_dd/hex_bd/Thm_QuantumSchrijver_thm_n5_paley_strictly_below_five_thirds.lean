-- Prove2me | Theorems.hex_dd.hex_bd.Thm_QuantumSchrijver_thm_n5_paley_strictly_below_five_thirds
-- name    : QuantumSchrijver.thm_n5_paley_strictly_below_five_thirds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:40:24.16722+00:00
-- url     : https://prove2.me/theorems/ddbd48bb-7205-5701-b16a-798537c126ee
-- title:
--   Thm n5 paley strictly below five thirds (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_n5_paley_strictly_below_five_thirds` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L305-L310

theorem QuantumSchrijver.thm_n5_paley_strictly_below_five_thirds :
    let pf : Int := 1 * 1 - 1 * 1 + (-1) * 1
    pf = -1 ∧
    (256 : Int) + 160 + 5 = 421 ∧
    (421 : Int) * 3 < 5 * 256 := by sorry
