-- Prove2me | Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_fac_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:20.859194+00:00
-- url     : https://prove2.me/theorems/e0900fd4-22f4-5f48-a1a3-c894789e8e23
-- title:
--   The composition isomorphism of right derived functors read through the units
-- statement:
--   For additive $F$, $G$ with $F$ preserving injectives and $K\in K^+$, the derived unit of $GF$ followed by $R(GF)\cong RG\circ RF$ equals the composition on $K^+$, the derived unit of $G$ at $F(K)$ and $RG$ of the derived unit of $F$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

open WeilConjectures WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]

@[reassoc]

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_fac_app (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by sorry
