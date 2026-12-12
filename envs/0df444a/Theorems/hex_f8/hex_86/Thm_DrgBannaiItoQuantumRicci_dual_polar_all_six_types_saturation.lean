-- Prove2me | Theorems.hex_f8.hex_86.Thm_DrgBannaiItoQuantumRicci_dual_polar_all_six_types_saturation
-- name    : DrgBannaiItoQuantumRicci.dual_polar_all_six_types_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:01:42.726576+00:00
-- url     : https://prove2.me/theorems/f886a184-4a8e-5b7c-a2e7-9a4cad1954d1
-- title:
--   Dual polar all six types saturation
-- statement:
--   Theorem 13: ALL Six Dual Polar Graph Families (`D_d(q), ^2A_{2d-1}(r), B_d(q), C_d(q), ^2A_{2d}(r), ^2D_{d+1}(q)`).
--   With `Q_e = q^e >= 1`, `a1 = Q_e - 1`, `c2 = q + 1`, `N(w) ≅ (k/Q_e) K_{Q_e}`, BOTH excited eigenvalues
--   `f(Q_e - 1)` and `f(-1)` strictly exceed `a1/4 + 1 > a1/4 + 1/v` for ALL `q >= 2, Q_e >= 1, k >= 2`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.dual_polar_all_six_types_saturation` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L377-L396

theorem DrgBannaiItoQuantumRicci.dual_polar_all_six_types_saturation (q Qe k : Int) (hq : q ≥ 2) (hQe : Qe ≥ 1) (hk : k ≥ 2) :
    let a1 := Qe - 1
    let c2 := q + 1
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c (Qe - 1) = (a1 + 4) * c2 + 2 * k * (q - 1) ∧
    f4c (-1)     = f4c (Qe - 1) + 4 * Qe ∧
    f4c (Qe - 1) > (a1 + 4) * c2 ∧
    f4c (-1)     > (a1 + 4) * c2 := by sorry
