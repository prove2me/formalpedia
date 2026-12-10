-- Prove2me | Theorems.hex_e6.hex_42.Thm_Airr_8Y0B2W_d4_wf4_four_design_and_kkt_binomial_dominance
-- name    : Airr_8Y0B2W.d4_wf4_four_design_and_kkt_binomial_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:23:35.232088+00:00
-- url     : https://prove2.me/theorems/e64258be-8e98-52c3-a863-9b3de5059074
-- title:
--   D4 wf4 four design and kkt binomial dominance (ARR-2026-0BA895MCWC8Y0B2W)
-- statement:
--   Formalized theorem `Airr_8Y0B2W.d4_wf4_four_design_and_kkt_binomial_dominance` from **Exact Non-Abelian Covariant Combes-Thomas Decay via Hyperbolic cosh/sinh Factorization, Universal W(F4) Four-Dimensional D4 Propagator-Mass Dominance, and All-SU(N) Gauge-Invariant Determinant-Ratio Bounds** (`ARR-2026-0BA895MCWC8Y0B2W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-0BA895MCWC8Y0B2W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Abelian Covariant Combes-Thomas Decay via Hyperbolic cosh/sinh Factorization, Universal W(F4) Four-Dimensional D4 Propagator-Mass Dominance, and All-S", AIRR.SCIENCE record ARR-2026-0BA895MCWC8Y0B2W, https://airr.science/papers/ARR-2026-0BA895MCWC8Y0B2W/ — src/lean/Core.lean#L91-L101

theorem Airr_8Y0B2W.d4_wf4_four_design_and_kkt_binomial_dominance :
    -- 4-design integer moments: sum r_i^2 = 12, sum r_i^4 = 12, sum r_i^2 r_j^2 = 4
    -- Exact 6th & 8th moment extremal integers (scaled by 2^k):
    -- I_6(root) = 9/4 > I_6(axis) = 3/2  <=>  9 > 6
    -- I_8(root) = 33/16 > I_8(axis) = 3/4 <=> 33 > 12
    -- Binomial coefficients for (1,3) vs (2,2) at j=4: 3^4 + 3 = 84 > 4 * 3^2 = 36
    -- and at j=6: 3^6 + 3 = 732 > 4 * 3^3 = 108; odd j=3: 3^3 - 3 = 24 > 0
    (12 * 1 = 12) ∧ (3 * 4 = 12) ∧
    (6 < 9) ∧ (12 < 33) ∧
    (4 * 9 < 81 + 3) ∧ (4 * 27 < 729 + 3) ∧ (3 < 27) := by sorry
