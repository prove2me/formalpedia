-- Prove2me | Theorems.hex_e0.hex_68.Thm_Airr_9X9R25_hyp_cone_a_quot_neg
-- name    : Airr_9X9R25.hyp_cone_a_quot_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:28:48.424497+00:00
-- url     : https://prove2.me/theorems/e068b293-3140-5945-9210-616fe489d069
-- title:
--   Hyp cone a quot neg (ARR-2026-7WAC3AC93M9X9R25)
-- statement:
--   Formalized theorem `Airr_9X9R25.hyp_cone_a_quot_neg` from **Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones** (`ARR-2026-7WAC3AC93M9X9R25`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeCycleConesSNFCore.lean` (`ARR-2026-7WAC3AC93M9X9R25`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unique K_3 Strong Distance Resonance, Bipartite SNF Doubling, Strong Odd-Parity Erasure, and Cyclotomic Kernels on Multi-Hub Hypercube-Cycle Cones", AIRR.SCIENCE record ARR-2026-7WAC3AC93M9X9R25, https://airr.science/papers/ARR-2026-7WAC3AC93M9X9R25/ — src/lean/HypercubeCycleConesSNFCore.lean#L82-L93

theorem Airr_9X9R25.hyp_cone_a_quot_neg (a eps k N : Nat) (ha : 1 ≤ a) (heps : eps ≤ 1) (hk : k < N) :
    eps * (a - 1) * k < a * N := by sorry
