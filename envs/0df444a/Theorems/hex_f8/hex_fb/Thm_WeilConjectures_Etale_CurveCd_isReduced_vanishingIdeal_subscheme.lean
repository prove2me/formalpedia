-- Prove2me | Theorems.hex_f8.hex_fb.Thm_WeilConjectures_Etale_CurveCd_isReduced_vanishingIdeal_subscheme
-- name    : WeilConjectures.Etale.CurveCd.isReduced_vanishingIdeal_subscheme
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:10.366344+00:00
-- url     : https://prove2.me/theorems/f8fb3f77-379a-577d-81ad-224ecdf56714
-- title:
--   The closed subscheme cut out by the vanishing ideal of a closed set is reduced
-- statement:
--   For a scheme $X$ and a closed subset $C\subseteq X$, the closed subscheme of $X$ defined by the ideal sheaf of functions vanishing on $C$ (Mathlib's `IdealSheafData.vanishingIdeal`) is reduced.
-- source:
--   Standard fact (reduced induced closed subscheme structure); auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.isReduced_vanishingIdeal_subscheme {X : Scheme.{0}} (C : TopologicalSpace.Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by sorry
