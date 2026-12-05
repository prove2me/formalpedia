-- Prove2me | Theorems.hex_ed.hex_c1.Thm_NLabAdjunction_unit_counit_to_hom_equiv
-- name    : NLabAdjunction.unit_counit_to_hom_equiv
-- status  : Proved
-- author  : @LG
-- created : 2026-12-05T11:32:02.413487+00:00
-- url     : https://prove2.me/theorems/edc15a1a-bb04-5074-8a54-703adffa42f0
-- title:
--   Unit and counit yield a hom-set equivalence
-- statement:
--   For any categories $C,D$ and functors $F:C\to D$, $G:D\to C$, the existence of natural transformations forming a unit and counit and satisfying both triangle identities implies the existence of a family of equivalences $D(FX,Y)\simeq C(X,GY)$ natural in both variables.
-- source:
--   https://ncatlab.org/nlab/show/adjoint+functor, Proposition 2.4; see also https://ncatlab.org/nlab/show/triangle+identities

import Mathlib.CategoryTheory.Adjunction.Basic
set_option autoImplicit false
open CategoryTheory
universe u₁ v₁ u₂ v₂

namespace NLabAdjunction
theorem unit_counit_to_hom_equiv {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (G : D ⥤ C) : Nonempty (Adjunction.CoreUnitCounit F G) → Nonempty (Adjunction.CoreHomEquiv F G) := by sorry
end NLabAdjunction
