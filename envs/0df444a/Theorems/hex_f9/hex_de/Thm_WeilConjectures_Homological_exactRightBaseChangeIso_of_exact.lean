-- Prove2me | Theorems.hex_f9.hex_de.Thm_WeilConjectures_Homological_exactRightBaseChangeIso_of_exact
-- name    : WeilConjectures.Homological.exactRightBaseChangeIso_of_exact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:33.261763+00:00
-- url     : https://prove2.me/theorems/f9de7804-7318-5f68-b17f-1aaffb34700c
-- title:
--   The derived exchange of exact functors is the lifted square
-- statement:
--   For $\beta:R_1G\cong HR_2$ with all functors exact, the derived exchange `exactRightBaseChangeIso β`, conjugated by $RR_i\cong R_i^+$, is the lifted square `plusSquareIso β`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {R₁ : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {R₂ : D ⥤ C}
  [R₁.Additive] [G.Additive] [H.Additive] [R₂.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
omit [EnoughInjectives C]

theorem WeilConjectures.Homological.exactRightBaseChangeIso_of_exact (β : R₁ ⋙ G ≅ H ⋙ R₂) :
    Functor.whiskerRight (rightDerivedExactNatIso R₁).inv (pullPlus G) ≫ (exactRightBaseChangeIso β).hom ≫
        Functor.whiskerLeft (pullPlus H) (rightDerivedExactNatIso R₂).hom =
      (plusSquareIso β).hom := by sorry
