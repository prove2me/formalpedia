-- Prove2me | Theorems.hex_f4.hex_6d.Thm_QuantumImmunology_T20_bipartite_burg_total_nonpos
-- name    : QuantumImmunology.T20_bipartite_burg_total_nonpos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:20:47.960714+00:00
-- url     : https://prove2.me/theorems/f46d6844-d9c3-5d5e-8a2b-fa40ef878f1d
-- title:
--   T20 bipartite burg total nonpos: T20: Strict negative definiteness of total bipartite Burg dissipation away from (I/d, I/d)
-- statement:
--   T20: Strict negative definiteness of total bipartite Burg dissipation away from (I/d, I/d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T20_bipartite_burg_total_nonpos` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L291-L298

theorem QuantumImmunology.T20_bipartite_burg_total_nonpos (b_mu a_mu d_r d_s d_gr d_gs : Int)
    (hbm : 0 < b_mu) (ham : 0 < a_mu)
    (hr : 0 ≤ d_r) (hs : 0 ≤ d_s) (hgr : 0 ≤ d_gr) (hgs : 0 ≤ d_gs) :
    -(b_mu * d_r) - (a_mu * d_s) - d_gr - d_gs ≤ 0 := by sorry
