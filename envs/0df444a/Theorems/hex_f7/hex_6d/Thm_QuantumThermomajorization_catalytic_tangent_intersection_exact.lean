-- Prove2me | Theorems.hex_f7.hex_6d.Thm_QuantumThermomajorization_catalytic_tangent_intersection_exact
-- name    : QuantumThermomajorization.catalytic_tangent_intersection_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:11.705332+00:00
-- url     : https://prove2.me/theorems/f76db362-cbb2-5001-a01f-311cfb491462
-- title:
--   Catalytic tangent intersection exact: Theorem 1 (Thm 2.1a): Exact cleared-denominator intersection of the two
-- statement:
--   Theorem 1 (Thm 2.1a): Exact cleared-denominator intersection of the two
--       supporting-tangent branches (theta/C_* + (1 - theta)) and (theta + R*(1 - theta)):
--       for R = rn/rd > 1 (rd < rn) and C_* = cn/cd in (0, 1] (0 < cn <= cd),
--       setting D = rd*cd + cn*(rn - 2*rd) > 0, both branches agree at
--       theta^* = cn*(rn - rd) / D and yield the exact common ceiling (rn*cd - cn*rd) / D.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.catalytic_tangent_intersection_exact` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L35-L58

theorem QuantumThermomajorization.catalytic_tangent_intersection_exact (rn rd cn cd : Int)
    (hrd : 0 < rd) (hR : rd < rn) (hcn : 0 < cn) (hC : cn ≤ cd) :
    let D := rd * cd + cn * (rn - 2 * rd)
    let theta_num := cn * (rn - rd)
    0 < D ∧
    0 ≤ theta_num ∧
    theta_num ≤ D ∧
    -- Branch 1 cleared numerator: (theta_num * cd + (D - theta_num) * cn) = cn * (rn * cd - cn * rd)
    theta_num * cd + (D - theta_num) * cn = cn * (rn * cd - cn * rd) ∧
    -- Branch 2 cleared numerator: (theta_num * rd + (D - theta_num) * rn) = rd * (rn * cd - cn * rd)
    theta_num * rd + (D - theta_num) * rn = rd * (rn * cd - cn * rd) := by sorry
