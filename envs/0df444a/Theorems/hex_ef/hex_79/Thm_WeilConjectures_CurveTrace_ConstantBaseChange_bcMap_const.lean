-- Prove2me | Theorems.hex_ef.hex_79.Thm_WeilConjectures_CurveTrace_ConstantBaseChange_bcMap_const
-- name    : WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:35:01.368149+00:00
-- url     : https://prove2.me/theorems/ef7987a1-9084-572e-9fdd-5d4c169b74c9
-- title:
--   The canonical map of constant sheaves commutes with base change
-- statement:
--   For a cartesian square $Y'=Y\times_XX'$ (universe $0$) and an abelian group $A$, $g^{*}$ of $\underline A_X\to f_*\underline A_Y$, followed by the base change map and the identification $g'^{*}\underline A\cong\underline A$, equals the identification $g^{*}\underline A\cong\underline A$ followed by $\underline A_{X'}\to f'_*\underline A_{Y'}$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.ConstantBaseChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

theorem WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const (A : Ab.{1}) :
    (smallEtalePullback g).map (can f A) ≫ (bcMap h).app (const Y A) ≫
        (smallEtalePushforward f').map (constIso g' A).hom =
      (constIso g A).hom ≫ can f' A := by sorry
