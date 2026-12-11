-- Prove2me | Theorems.hex_df.hex_55.Thm_BkmEntropicCurvature_thm23_global_bloch_collapse_strictly_negative
-- name    : BkmEntropicCurvature.thm23_global_bloch_collapse_strictly_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:16:15.519102+00:00
-- url     : https://prove2.me/theorems/df552f05-ce93-5ada-97dd-96f6a5f86baa
-- title:
--   Thm23 global bloch collapse strictly negative: Theorem 23: Strict negativity of the global O(Om) slope whenever eta > 0, g > 0, ar > r, s < 0:
-- statement:
--   Theorem 23: Strict negativity of the global O(Om) slope whenever eta > 0, g > 0, ar > r, s < 0:
--       2*eta*g*(ar - r)*s < 0, proving kappa_ent^{glob}(Om) -> -inf as Om -> +inf!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm23_global_bloch_collapse_strictly_negative` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L343-L354

theorem BkmEntropicCurvature.thm23_global_bloch_collapse_strictly_negative (g eta r s ar : Int)
    (hg : g > 0) (heta : eta > 0) (har : ar > r) (hs : s < 0) :
    2 * eta * g * (ar - r) * s < 0 := by sorry
