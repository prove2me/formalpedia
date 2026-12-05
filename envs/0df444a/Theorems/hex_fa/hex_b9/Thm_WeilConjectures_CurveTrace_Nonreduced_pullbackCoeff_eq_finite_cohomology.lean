-- Prove2me | Theorems.hex_fa.hex_b9.Thm_WeilConjectures_CurveTrace_Nonreduced_pullbackCoeff_eq_finite_cohomology
-- name    : WeilConjectures.CurveTrace.Nonreduced.pullbackCoeff_eq_finite_cohomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:57:00.536148+00:00
-- url     : https://prove2.me/theorems/fab91d2b-84cd-5adf-aa8d-8512eb7d74d1
-- title:
--   Pullback along a finite map through a coefficient map is cohomology of the pushforward
-- statement:
--   For $a:Z\to Y$ finite, $\beta:F\to a_*G$, $q\in\mathbb N$ and $x\in H^q(Y,F)$, the pullback `pullbackCoeff a β q x` $\in H^q(Z,G)$ equals the image of $H^q(\beta)(x)$ under the identification $H^q(Y,a_*G)\cong H^q(Z,G)$ (`HFinite`, finite pushforward is exact).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.pullbackCoeff_eq_finite_cohomology
    {Y Z : Scheme.{0}} (a : Z ⟶ Y) [IsFinite a]
    {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Z}
    (β : F ⟶ (smallEtalePushforward a).obj G) (q : ℕ) (x : F.H q) :
    pullbackCoeff a β q x = HFinite a G q (Sheaf.H.map β q x) := by sorry
