-- Prove2me | Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
-- name    : WeilConjectures.PoincareDuality.FinPush.mapExactFunctor_natTrans
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:33.115247+00:00
-- url     : https://prove2.me/theorems/facf7565-ae8a-518d-aad0-9ba906e7c5c0
-- title:
--   Exact functors on Ext classes are natural
-- statement:
--   For a natural transformation $\alpha:F\to F'$ of exact functors and $x\in\mathrm{Ext}^n(X,Y)$, $F(x)\cdot\alpha_Y=\alpha_X\cdot F'(x)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe w w' u u' v v'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem WeilConjectures.PoincareDuality.FinPush.mapExactFunctor_natTrans [EnoughInjectives C] (α : F ⟶ F') {X Y : C} {n : ℕ}
    (x : Ext X Y n) :
    (x.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n) =
      (Ext.mk₀ (α.app X)).comp (x.mapExactFunctor F') (zero_add n) := by sorry
