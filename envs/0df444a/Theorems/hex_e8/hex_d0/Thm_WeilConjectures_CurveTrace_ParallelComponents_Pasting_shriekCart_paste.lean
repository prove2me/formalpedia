-- Prove2me | Theorems.hex_e8.hex_d0.Thm_WeilConjectures_CurveTrace_ParallelComponents_Pasting_shriekCart_paste
-- name    : WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:57.787868+00:00
-- url     : https://prove2.me/theorems/e8d0fc5f-d609-51fe-916f-1fe4bbcf4172
-- title:
--   Base change of extension by zero along pasted cartesian squares
-- statement:
--   For cartesian squares $P_2=U\times_XY_2$ and $P_1=P_2\times_{Y_2}Y_1$ with $j$, $j_2$, $j_1$ étale (universe $0$), the base change isomorphism for $j_!$ along the composite square is the composite of those along the two squares, up to the composition isomorphisms of pullbacks.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X Y₁ Y₂ P₁ P₂ : Scheme.{0}} {j : U ⟶ X} [Etale j] {f₂ : Y₂ ⟶ X} {p₂ : P₂ ⟶ U}
  {j₂ : P₂ ⟶ Y₂} [Etale j₂] (H₂ : IsPullback p₂ j₂ j f₂) {f₁ : Y₁ ⟶ Y₂} {p₁ : P₁ ⟶ P₂}
  {j₁ : P₁ ⟶ Y₁} [Etale j₁] (H₁ : IsPullback p₁ j₁ j₂ f₁)

theorem WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_paste (F : SmallEtaleAbelianSheaf U) :
    (shriekCartesianIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app F =
      (smallEtalePullbackComp f₁ f₂).hom.app ((shriek j).obj F) ≫
        (smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
        (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F) := by sorry
