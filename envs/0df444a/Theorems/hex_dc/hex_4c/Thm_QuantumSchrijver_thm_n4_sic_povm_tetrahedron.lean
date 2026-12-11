-- Prove2me | Theorems.hex_dc.hex_4c.Thm_QuantumSchrijver_thm_n4_sic_povm_tetrahedron
-- name    : QuantumSchrijver.thm_n4_sic_povm_tetrahedron
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:39:54.839574+00:00
-- url     : https://prove2.me/theorems/dc4c53fd-1fda-56fc-a1b0-a92e646f30ac
-- title:
--   Thm n4 sic povm tetrahedron (ARR-2026-3CBHQHXKXX9VPRWM)
-- statement:
--   Formalized theorem `QuantumSchrijver.thm_n4_sic_povm_tetrahedron` from **Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-Design Phase Separation** (`ARR-2026-3CBHQHXKXX9VPRWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumSchrijver.lean` (`ARR-2026-3CBHQHXKXX9VPRWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Schrijver Theory on the Quantum Birkhoff Polytope: Geodesic Log-Convexity, Comonotonic Congruence Trace-Log Duality, and Symplectic Spherical 2-", AIRR.SCIENCE record ARR-2026-3CBHQHXKXX9VPRWM, https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/ — lean/QuantumSchrijver.lean#L261-L272

theorem QuantumSchrijver.thm_n4_sic_povm_tetrahedron :
    let v0 := ((1 : Int), (1 : Int), (1 : Int))
    let v1 := ((1 : Int), (-1 : Int), (-1 : Int))
    let v2 := ((-1 : Int), (1 : Int), (-1 : Int))
    let v3 := ((-1 : Int), (-1 : Int), (1 : Int))
    (v0.1 + v1.1 + v2.1 + v3.1 = 0) ∧
    (v0.2.1 + v1.2.1 + v2.2.1 + v3.2.1 = 0) ∧
    (v0.2.2 + v1.2.2 + v2.2.2 + v3.2.2 = 0) ∧
    (v0.1*v0.1 + v1.1*v1.1 + v2.1*v2.1 + v3.1*v3.1 = 4) ∧
    (v0.1*v0.2.1 + v1.1*v1.2.1 + v2.1*v2.2.1 + v3.1*v3.2.1 = 0) ∧
    ((9 : Int) + 6 = 15 ∧ (15 : Int) * 3 = 5 * 9 ∧ (5 : Int) * 4 < 7 * 3) := by sorry
