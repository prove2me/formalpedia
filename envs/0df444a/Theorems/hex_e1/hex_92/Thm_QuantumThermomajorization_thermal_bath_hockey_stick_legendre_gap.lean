-- Prove2me | Theorems.hex_e1.hex_92.Thm_QuantumThermomajorization_thermal_bath_hockey_stick_legendre_gap
-- name    : QuantumThermomajorization.thermal_bath_hockey_stick_legendre_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:23:54.145699+00:00
-- url     : https://prove2.me/theorems/e192d975-d410-5e1e-b3bb-33eb21ba2f52
-- title:
--   Thermal bath hockey stick legendre gap: Theorem 24 (Thm 6.1b): Exact Legendre-duality hockey-stick inequality behind the
-- statement:
--   Theorem 24 (Thm 6.1b): Exact Legendre-duality hockey-stick inequality behind the
--       Thermal-Bath Approximate-Output Floor ||rho_q' - rho_q||_1 >= 2*Delta_th(p -> q; g):
--       if L_p(x*) - t*x* = E_t(p||g) and E_t(q||g) >= L_q(x*) - t*x*, then
--       E_t(q||g) - E_t(p||g) >= L_q(x*) - L_p(x*) strictly independent of bath dimension k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.thermal_bath_hockey_stick_legendre_gap` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L569-L576

theorem QuantumThermomajorization.thermal_bath_hockey_stick_legendre_gap (Lp Lq tx Ep Eq : Int)
    (hEp : Ep = Lp - tx) (hEq : Lq - tx ≤ Eq) (hviol : Lp < Lq) :
    Lq - Lp ≤ Eq - Ep ∧ 0 < 2 * (Eq - Ep) := by sorry
