-- Prove2me | Theorems.hex_f5.hex_ed.Thm_CartanKillingDeligneQuantumRicci_dn_six_eigenvalues_exact
-- name    : CartanKillingDeligneQuantumRicci.dn_six_eigenvalues_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:25:52.97296+00:00
-- url     : https://prove2.me/theorems/f5edbbd6-358f-5a95-99f0-936369d0b12b
-- title:
--   Dn six eigenvalues exact: Theorem 4: All six exact eigenvalues of `M^(e_1 + e_2)(D_n)` for all `n >= 4`
-- statement:
--   Theorem 4: All six exact eigenvalues of `M^(e_1 + e_2)(D_n)` for all `n >= 4`
--   derived directly from its six orbital entries `(T0, T1, T2, T3, T4, T5)` cleared by
--   `8 * n * (n - 1) * (n - 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.dn_six_eigenvalues_exact` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L105-L132

theorem CartanKillingDeligneQuantumRicci.dn_six_eigenvalues_exact (n : Int) :
    let V := 2 * n * (n - 1)
    let smD := V - 1
    let T0D := (8 * n * n - 33 * n + 32) * V - smD
    let T1D := 2 * (n - 3) * V - smD
    let T2D := -(3 * n - 4) * V - smD
    let T3D := -2 * (n - 2) * (n - 2) * V - smD
    let T4D := 2 * (n - 2) * V - smD
    let T5D := (n - 2) * V - smD
    -- 1. Constant mode 1 (mult 1): lambda_0 = (2n - 5)/4 + 1/(2n(n-1))
    T0D + T1D + 2 * (n - 3) * T2D + T3D + T4D + 2 * (n - 3) * T5D
      = ((2 * n - 5) * V + 4) * (n - 2) ∧
    -- 2. Coordinate-pair sign-odd invariant mode (mult 1): lambda_1 = (2n - 1)/4
    T0D + T1D + 2 * (n - 3) * T2D - T3D - T4D - 2 * (n - 3) * T5D
      = (2 * n - 1) * V * (n - 2) ∧
    -- 3. Sign-odd k-modes (mult n - 2): lambda_2 = (6n - 17)/4
    T0D - T1D + T3D - T4D = (6 * n - 17) * V * (n - 2) ∧
    -- 4. Sign-even traceless k-modes, symmetric (mult n - 3): lambda_3 = (6n - 5)/4
    T0D + T1D - 2 * T2D + T3D + T4D - 2 * T5D = (6 * n - 5) * V * (n - 2) ∧
    -- 5. Sign-odd k-modes, antisymmetric (mult n - 2): lambda_4 = (10n - 21)/4
    T0D - T1D - T3D + T4D = (10 * n - 21) * V * (n - 2) ∧
    -- 6. Sign-even traceless k-modes, antisymmetric (mult n - 3): lambda_5 = (10n - 13)/4
    T0D + T1D - 2 * T2D - T3D - T4D + 2 * T5D = (10 * n - 13) * V * (n - 2) := by sorry
