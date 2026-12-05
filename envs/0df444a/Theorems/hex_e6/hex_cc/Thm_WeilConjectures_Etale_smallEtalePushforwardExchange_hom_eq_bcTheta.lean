-- Prove2me | Theorems.hex_e6.hex_cc.Thm_WeilConjectures_Etale_smallEtalePushforwardExchange_hom_eq_bcTheta
-- name    : WeilConjectures.Etale.smallEtalePushforwardExchange_hom_eq_bcTheta
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:49.254683+00:00
-- url     : https://prove2.me/theorems/e6cc8112-a960-554c-856d-a2d608ada689
-- title:
--   Two constructions of the exchange of pushforwards agree
-- statement:
--   For a cartesian square $(g',f',f,g)$, the exchange $g'_*\circ f_*\cong f'_*\circ g_*$ of small étale pushforwards (`smallEtalePushforwardExchange`) equals the isomorphism `bcTheta` used for base change.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

theorem WeilConjectures.Etale.smallEtalePushforwardExchange_hom_eq_bcTheta (h : IsPullback g' f' f g) :
    (smallEtalePushforwardExchange h.w).hom = bcTheta h := by sorry
