-- Prove2me | Theorems.hex_fe.hex_50.Thm_QuantumThermomajorization_correlated_thermal_corner_deficit
-- name    : QuantumThermomajorization.correlated_thermal_corner_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:25:10.862964+00:00
-- url     : https://prove2.me/theorems/fe50cabe-0e14-5d11-8a33-7ca3ff386fe9
-- title:
--   Correlated thermal corner deficit: Theorem 20 (Thm 6.1a): Exact cleared-denominator deficit on the peak shell
-- statement:
--   Theorem 20 (Thm 6.1a): Exact cleared-denominator deficit on the peak shell
--       I* x J* in correlated thermal catalysis when r_p < r_q:
--       writing r_p = rpn/rpd < rqn/rqd = r_q and r_c = c_j/(g_C)_j on J*,
--       G_{I*}*(r_q - r_p)*C_* is strictly positive and equals the cleared corner deficit.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.correlated_thermal_corner_deficit` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L488-L499

theorem QuantumThermomajorization.correlated_thermal_corner_deficit (gi cj rpn rpd rqn rqd : Int)
    (hgi : 0 < gi) (hcj : 0 < cj)
    (hlt : rpn * rqd < rqn * rpd) :
    gi * cj * (rqn * rpd - rpn * rqd) > 0 ∧
    gi * (rqn * rpd) * cj - gi * (rpn * rqd) * cj = gi * cj * (rqn * rpd - rpn * rqd) := by sorry
