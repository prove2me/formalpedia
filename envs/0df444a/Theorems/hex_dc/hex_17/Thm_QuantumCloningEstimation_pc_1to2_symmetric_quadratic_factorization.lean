-- Prove2me | Theorems.hex_dc.hex_17.Thm_QuantumCloningEstimation_pc_1to2_symmetric_quadratic_factorization
-- name    : QuantumCloningEstimation.pc_1to2_symmetric_quadratic_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:09:52.687091+00:00
-- url     : https://prove2.me/theorems/dc1712e6-28a1-58d9-a271-5f82ca084d01
-- title:
--   Pc 1to2 symmetric quadratic factorization: Theorem 18 (Thm 5.1a): Exact 3x3 characteristic polynomial reduction of M_3(d; w, w)
-- statement:
--   Theorem 18 (Thm 5.1a): Exact 3x3 characteristic polynomial reduction of M_3(d; w, w)
--       at symmetric weights (recovering Fan et al. 2003).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.pc_1to2_symmetric_quadratic_factorization` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L279-L286

theorem QuantumCloningEstimation.pc_1to2_symmetric_quadratic_factorization (d lam w : Int) :
    lam * (lam - w * (d - 2)) * (lam - w * (d - 2))
      - w * w * (d - 1) * (lam - w * (d - 2))
      - w * w * (d - 1) * (lam - w * (d - 2))
    = (lam - w * (d - 2)) * (lam * lam - w * (d - 2) * lam - 2 * w * w * (d - 1)) := by sorry
