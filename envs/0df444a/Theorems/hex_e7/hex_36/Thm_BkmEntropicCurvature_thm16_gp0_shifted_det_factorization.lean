-- Prove2me | Theorems.hex_e7.hex_36.Thm_BkmEntropicCurvature_thm16_gp0_shifted_det_factorization
-- name    : BkmEntropicCurvature.thm16_gp0_shifted_det_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:15:40.315807+00:00
-- url     : https://prove2.me/theorems/e736d44e-d256-5cfc-8339-40bef1f20172
-- title:
--   Thm16 gp0 shifted det factorization: Theorem 16: Exact determinant factorization of H_A(gp = 0) - h*I_2 (cleared factor 4*rm^2*s2^2):
-- statement:
--   Theorem 16: Exact determinant factorization of H_A(gp = 0) - h*I_2 (cleared factor 4*rm^2*s2^2):
--       4 * rm^2 * s2^2 * det(H_A - h*I_2)
--       = 16 * Om^2 * (rm - 1) * (rm + 1) * (h^2 + 2*Om^2 - 2*Om^2*rm) * (h^2 + 2*Om^2 + 2*Om^2*rm)!
--       (Note h = g1/2 => h^2 + 2*Om^2 = (g1^2 + 8*Om^2)/4.)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm16_gp0_shifted_det_factorization` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L246-L259

theorem BkmEntropicCurvature.thm16_gp0_shifted_det_factorization (h Om rm : Int) :
    let s2 := h * h + 4 * Om * Om
    let d1 := 2 * h * (2 * Om * Om + h * h) - h * s2
    let d2 := h * (8 * Om * Om + h * h) - h * s2
    let off2 := (-8 * Om * Om * Om) * rm * rm + 4 * Om * (2 * Om * Om + h * h)
    4 * rm * rm * d1 * d2 - off2 * off2
    = 16 * Om * Om * (rm - 1) * (rm + 1)
      * (h * h + 2 * Om * Om - 2 * Om * Om * rm)
      * (h * h + 2 * Om * Om + 2 * Om * Om * rm) := by sorry
