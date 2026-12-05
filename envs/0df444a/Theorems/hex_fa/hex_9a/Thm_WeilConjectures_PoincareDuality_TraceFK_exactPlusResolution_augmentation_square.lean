-- Prove2me | Theorems.hex_fa.hex_9a.Thm_WeilConjectures_PoincareDuality_TraceFK_exactPlusResolution_augmentation_square
-- name    : WeilConjectures.PoincareDuality.TraceFK.exactPlusResolution_augmentation_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:02.820041+00:00
-- url     : https://prove2.me/theorems/fa9a4176-9146-5142-bde3-4c2b3aa74271
-- title:
--   Exact functors and augmentations of resolutions
-- statement:
--   Here `pullPlus F` is the functor induced on bounded-below derived categories by an exact functor $F$. For exact $F$ and an injective resolution $R$ of $X$ whose image is a resolution of $F(X)$, the augmentation of $F(R)$ is the image of the augmentation of $R$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_8b.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.TraceFormula
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [F.PreservesInjectiveObjects]

theorem WeilConjectures.PoincareDuality.TraceFK.exactPlusResolution_augmentation_square {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    (exactPlusSingleNatIso F 0).hom.app X ≫ toResolutionPlus J ≫
        DerivedCategory.Plus.Q.map d.hom =
      (pullPlus F).map (toResolutionPlus R) ≫ (mapPlusQIso F (resolutionPlus R)).hom := by sorry
