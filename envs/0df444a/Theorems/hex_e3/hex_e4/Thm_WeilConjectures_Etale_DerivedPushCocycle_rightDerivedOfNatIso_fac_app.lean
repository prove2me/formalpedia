-- Prove2me | Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_fac_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:30.894094+00:00
-- url     : https://prove2.me/theorems/e3e4d454-3c4e-5845-aedb-9fa8406c2834
-- title:
--   The isomorphism of right derived functors induced by a natural isomorphism, read through the units
-- statement:
--   For $a:F\cong G$ additive and $K\in K^+$, the derived unit of $F$ followed by $R(a)$ equals the termwise image of $a$ on $K^+$ followed by the derived unit of $G$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]
omit [EnoughInjectives B]

@[reassoc]

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_fac_app {F G : A ⥤ B} [F.Additive] [G.Additive] (a : F ≅ G)
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedOfNatIso a).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          (((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
            Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app K) ≫
        G.rightDerivedFunctorPlusUnit.app K := by sorry
