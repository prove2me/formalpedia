-- Prove2me | Theorems.hex_e6.hex_01.Thm_BkmEntropicCurvature_thm18_gp0_det_strict_positivity
-- name    : BkmEntropicCurvature.thm18_gp0_det_strict_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:17:16.279107+00:00
-- url     : https://prove2.me/theorems/e601d9e0-9a42-52b5-9326-f91dc501ec9c
-- title:
--   Thm18 gp0 det strict positivity: Theorem 18: Key positivity lemma for gp = 0 local MLSI constancy:
-- statement:
--   Theorem 18: Key positivity lemma for gp = 0 local MLSI constancy:
--       If rm > 1 (i.e. rho_m > 1) and 2*Om^2*rm < h^2 + 2*Om^2 (which follows immediately from
--       rho_m^2 = (1/(1-r^2)) * (r/artanh(r)) < 1/(1-r^2) <= ((h^2+2*Om^2)/(2*Om^2))^2!),
--       then the cleared determinant of H_A(gp = 0) - h*I_2 is STRICTLY POSITIVE for all Om != 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm18_gp0_det_strict_positivity` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L269-L297

theorem BkmEntropicCurvature.thm18_gp0_det_strict_positivity (h Om rm : Int)
    (hOm : Om ≠ 0) (hrm1 : rm > 1) (hbound : 2 * Om * Om * rm < h * h + 2 * Om * Om) :
    16 * Om * Om * (rm - 1) * (rm + 1)
      * (h * h + 2 * Om * Om - 2 * Om * Om * rm)
      * (h * h + 2 * Om * Om + 2 * Om * Om * rm) > 0 := by sorry
