-- Prove2me | Theorems.hex_fc.hex_a9.Thm_DrgBannaiItoQuantumRicci_halved_dual_polar_all_nq_parabola
-- name    : DrgBannaiItoQuantumRicci.halved_dual_polar_all_nq_parabola
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:04:34.975708+00:00
-- url     : https://prove2.me/theorems/fca99c2c-c402-5500-b513-f7665d347750
-- title:
--   Halved dual polar all nq parabola: Theorem 21: ALL Halved Dual Polar (Half-Spin) graphs `D_{n,n}(q)` (`n >= 4`, prime power `q >= 2`, BCN §9.4.C)
-- statement:
--   Theorem 21: ALL Halved Dual Polar (Half-Spin) graphs `D_{n,n}(q)` (`n >= 4`, prime power `q >= 2`, BCN §9.4.C).
--   Writing `X = q^(n-2) >= q^2`, `k = q*(q^2*X - 1)*(q*X - 1)/((q-1)*(q^2-1))`,
--   `a1 = (q^2*(q + 1)*X - q^3 - 2*q + 1)/(q - 1)`, `c2 = (q^2 + 1)*(q^2 + q + 1)`,
--   clearing `(q - 1)^2*(q + 1)` proves `(2*c2 - 4)*k > a1^2`, hence unconditional parabola saturation `M > 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.halved_dual_polar_all_nq_parabola` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L637-L710

theorem DrgBannaiItoQuantumRicci.halved_dual_polar_all_nq_parabola (q X : Int) (hq : q ≥ 2) (hX : X ≥ q * q) :
    let k_num := q * ((q * q * X - 1) * (q * X - 1))
    let a1_num := q * q * (q + 1) * X - q * q * q - 2 * q + 1
    let c2 := (q * q + 1) * (q * q + q + 1)
    (2 * c2 - 4) * k_num > (q + 1) * (a1_num * a1_num) := by sorry
