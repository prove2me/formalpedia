-- Prove2me | Theorems.hex_ec.hex_bb.Thm_WeilConjectures_Etale_restrCartesianMate_id
-- name    : WeilConjectures.Etale.restrCartesianMate_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:01.642147+00:00
-- url     : https://prove2.me/theorems/ecbbe36c-79ce-5f7f-8935-4a34cd70b6e5
-- title:
--   The restriction mate of the identity square
-- statement:
--   For $v_X:X'\to X$ and the cartesian square with identity verticals, $v_X^*$ of the inverse of $1_X^*\cong\mathrm{id}$ followed by the restriction mate equals the inverse of $1_{X'}^*\cong\mathrm{id}$ at $v_X^*G$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat (restrCartesianMate)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "PB" => smallEtalePullback
variable {X Y X' : Scheme.{0}}

theorem WeilConjectures.Etale.restrCartesianMate_id (vX : X' ⟶ X) (h : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (G : SmallEtaleAbelianSheaf X) :
    (PB vX).map ((restrIdIso X).inv.app G) ≫ (restrCartesianMate (𝟙 X) vX vX (𝟙 X') h).app G =
      (restrIdIso X').inv.app ((PB vX).obj G) := by sorry
