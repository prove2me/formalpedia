-- Prove2me | Theorems.hex_e2.hex_f9.Thm_Airr_801954_SignedHermitianBN_unweighted_c7_bar_rigorous_ceiling
-- name    : Airr_801954.SignedHermitianBN.unweighted_c7_bar_rigorous_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:03:51.43447+00:00
-- url     : https://prove2.me/theorems/e2f95aa8-b275-553e-9e50-a4b387befb4b
-- title:
--   Unweighted c7 bar rigorous ceiling (ARR-2026-5Q25RX68VD801954)
-- statement:
--   Formalized theorem `Airr_801954.SignedHermitianBN.unweighted_c7_bar_rigorous_ceiling` from **Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% Golden-Ratio Corridor, and the Generalized Bloch-Sphere Rank Staircase** (`ARR-2026-5Q25RX68VD801954`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SignedHermitianBN.lean` (`ARR-2026-5Q25RX68VD801954`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% ", AIRR.SCIENCE record ARR-2026-5Q25RX68VD801954, https://airr.science/papers/ARR-2026-5Q25RX68VD801954/ — lean/SignedHermitianBN.lean#L256-L258

theorem Airr_801954.SignedHermitianBN.unweighted_c7_bar_rigorous_ceiling :
    let u_ub : Int := 18020 * 18020 + 18020 * 10000 - 2 * 10000 * 10000
    3 * u_ub ^ 2 < 2 * 14 * (10000 * 10000) ^ 2 := by sorry
