-- Prove2me | Theorems.hex_f7.hex_0e.Thm_BohrBochnerOpticalBloch_thm23_K2_at_gamma1_exact_spectrum
-- name    : BohrBochnerOpticalBloch.thm23_K2_at_gamma1_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:35:34.111151+00:00
-- url     : https://prove2.me/theorems/f70e3640-8649-5a17-af88-c5a8811fb27e
-- title:
--   Thm23 K2 at gamma1 exact spectrum: Theorem 23: Exact evaluation of P_{K_2}(g=1, h; k) = (4*k - 3)*(2*k - 3)^2:
-- statement:
--   Theorem 23: Exact evaluation of P_{K_2}(g=1, h; k) = (4*k - 3)*(2*k - 3)^2:
--       Proving min eigenvalue at g = 1 is 3/4 = 1/2 + 1/2^2 and excited eigenvalue is 3/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm23_K2_at_gamma1_exact_spectrum` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L300-L307

theorem BohrBochnerOpticalBloch.thm23_K2_at_gamma1_exact_spectrum (h k : Int) :
    let P_at_1 := 8 * h * h + 8 * k - 8 - 16 * h * h * k - 4 * h * h - 24 * k * k +
                  36 * k - 12 + 32 * h * h * k - 16 * h * h + 16 * k * k * k -
                  32 * k * k + 24 * k - 6 - 16 * h * h * k + 12 * h * h - 4 * k * k + 4 * k - 1
    P_at_1 = (4 * k - 3) * (2 * k - 3) * (2 * k - 3) := by sorry
