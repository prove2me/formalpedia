-- Prove2me | Theorems.hex_dc.hex_86.Thm_WeilConjectures_Homological_mapHomotopyCategoryAdjunction_unit_app_quotient
-- name    : WeilConjectures.Homological.mapHomotopyCategoryAdjunction_unit_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:29.948736+00:00
-- url     : https://prove2.me/theorems/dc86af9c-09f6-58dc-87c2-bb1c8f04ad1c
-- title:
--   The unit on homotopy categories, on the image of a complex
-- statement:
--   For an adjunction $F\dashv G$ of additive functors and a complex shape $c$, the unit of the induced adjunction on homotopy categories at the image of a complex $K$ is the image of the unit on complexes at $K$, followed by the canonical isomorphisms.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] {ι : Type*}
variable (adj : F ⊣ G) (c : ComplexShape ι)
  [(HomotopyCategory.quotient C c).IsLocalization (HomologicalComplex.homotopyEquivalences C c)]
  [(HomotopyCategory.quotient D c).IsLocalization (HomologicalComplex.homotopyEquivalences D c)]

theorem WeilConjectures.Homological.mapHomotopyCategoryAdjunction_unit_app_quotient (K : HomologicalComplex C c) :
    (mapHomotopyCategoryAdjunction adj c).unit.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient C c).map ((mapHomologicalComplexUnit adj c).app K) ≫
        (G.mapHomotopyCategoryFactors c).inv.app ((F.mapHomologicalComplex c).obj K) ≫
          (G.mapHomotopyCategory c).map ((F.mapHomotopyCategoryFactors c).inv.app K) := by sorry
