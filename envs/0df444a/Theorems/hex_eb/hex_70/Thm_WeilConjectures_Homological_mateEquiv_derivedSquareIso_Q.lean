-- Prove2me | Theorems.hex_eb.hex_70.Thm_WeilConjectures_Homological_mateEquiv_derivedSquareIso_Q
-- name    : WeilConjectures.Homological.mateEquiv_derivedSquareIso_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:31.089246+00:00
-- url     : https://prove2.me/theorems/eb709f96-3aed-50c2-8268-fad7ebc84cf2
-- title:
--   Mates of exact adjunctions lift to derived categories, on the image of a complex
-- statement:
--   Form of `mateEquiv_derivedSquareIso` at the image of a complex $K$, through the units of the derived adjunctions.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
import Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.mateEquiv_derivedSquareIso_Q (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) (K : CochainComplex A ℤ) :
    G.mapDerivedCategory.map ((exactDerivedAdjunction a₁).unit.app (DerivedCategory.Q.obj K)) ≫
        (derivedSquareIso β).hom.app (L₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      (exactDerivedAdjunction a₂).unit.app (G.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        R₂.mapDerivedCategory.map ((derivedSquareIso α).hom.app (DerivedCategory.Q.obj K)) := by sorry
