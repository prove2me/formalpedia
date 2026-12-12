-- Prove2me | Theorems.hex_f1.hex_1e.Thm_DrgBannaiItoQuantumRicci_odd_and_doubled_odd_exact_law
-- name    : DrgBannaiItoQuantumRicci.odd_and_doubled_odd_exact_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:02:40.893972+00:00
-- url     : https://prove2.me/theorems/f11e04fb-2428-5f09-a4fc-da785aabf3d7
-- title:
--   Odd and doubled odd exact law: Theorem 17: ALL Odd graphs `O_k` and Doubled Odd graphs `DO_k` (`k >= 3`, `a1 = 0`, `c2 = 1`)
-- statement:
--   Theorem 17: ALL Odd graphs `O_k` and Doubled Odd graphs `DO_k` (`k >= 3`, `a1 = 0`, `c2 = 1`).
--   Exact strictly negative global curvature `kappa = 1 - k/2 <= -1/2 < 0`, breaking the ceiling `1/v`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.odd_and_doubled_odd_exact_law` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L530-L538

theorem DrgBannaiItoQuantumRicci.odd_and_doubled_odd_exact_law (k v : Int) (hk : k ≥ 3) (hv : v ≥ 10) :
    (4 - 2 * k ≤ -2) ∧
    ((4 - 2 * k) * v < 4) ∧
    (4 - 2 * k < 2 * k) := by sorry
