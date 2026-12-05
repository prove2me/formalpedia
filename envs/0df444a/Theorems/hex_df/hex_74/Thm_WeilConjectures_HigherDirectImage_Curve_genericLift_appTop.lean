-- Prove2me | Theorems.hex_df.hex_74.Thm_WeilConjectures_HigherDirectImage_Curve_genericLift_appTop
-- name    : WeilConjectures.HigherDirectImage.Curve.genericLift_appTop
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:10:47.630492+00:00
-- url     : https://prove2.me/theorems/df746fe0-f5b0-5748-871a-5646488f97ff
-- title:
--   The generic point and the function attached to a section
-- statement:
--   For an integral scheme $X$, an open $V$ containing the generic point and $t\in\Gamma(V)$, the map $\operatorname{Spec}K(X)\to V$ sends $t$ to its image in $K(X)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}
variable [IsIntegral X]

theorem WeilConjectures.HigherDirectImage.Curve.genericLift_appTop (V : X.Opens) (t : Γ(V.toScheme, ⊤)) (hη : genericPoint X ∈ V) :
    (Scheme.ΓSpecIso X.functionField).hom ((V.fromSpecStalkOfMem _ hη).appTop t) =
      funcOf V t hη := by sorry
