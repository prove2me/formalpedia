-- Prove2me | Theorems.hex_f0.hex_40.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusAdjunction_unit_app_quotient
-- name    : WeilConjectures.Homological.mapHomotopyCategoryPlusAdjunction_unit_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:24.498043+00:00
-- url     : https://prove2.me/theorems/f0402cf9-fb17-5af3-8cfc-37832dc13a13
-- title:
--   The unit of an adjunction of additive functors on bounded below homotopy categories
-- statement:
--   For an adjunction $F\dashv G$ of additive functors and a bounded below complex $L$, the unit of the induced adjunction on $K^+$ at the image of $L$ is the image of the termwise unit $L\to GF(L)$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

theorem WeilConjectures.Homological.mapHomotopyCategoryPlusAdjunction_unit_app_quotient (adj : F ⊣ G)
    (L : CochainComplex.Plus C) :
    (mapHomotopyCategoryPlusAdjunction adj).unit.app ((HomotopyCategory.Plus.quotient C).obj L) =
      (HomotopyCategory.Plus.quotient C).map (X := L)
        (Y := G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj L))
        (ObjectProperty.homMk ((mapHomologicalComplexUnit adj (ComplexShape.up ℤ)).app L.obj)) := by sorry
