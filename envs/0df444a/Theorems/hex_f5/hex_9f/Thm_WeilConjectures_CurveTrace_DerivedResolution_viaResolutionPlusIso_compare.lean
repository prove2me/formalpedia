-- Prove2me | Theorems.hex_f5.hex_9f.Thm_WeilConjectures_CurveTrace_DerivedResolution_viaResolutionPlusIso_compare
-- name    : WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:45.260389+00:00
-- url     : https://prove2.me/theorems/f59f2b87-de2e-5a8b-8243-071f93fc2fc4
-- title:
--   Comparison isomorphisms through two acyclic resolutions agree
-- statement:
--   For two $F$-acyclic resolutions $K\to s$ and $L\to t$ of the same bounded below complex related by a map $\varphi$ of resolutions, the comparison isomorphisms $RF\simeq F(\text{resolution})$ are compatible with $F(\varphi)$ in the bounded below derived category.
-- source:
--   Auxiliary lemma of this formalization (derived functors, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.DerivedResolution
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K L : CochainComplex.Plus C)
  (s : singlePlus A ⟶ K) (t : singlePlus A ⟶ L) [QuasiIso s.hom] [QuasiIso t.hom]
  (φ : K ⟶ L) (hφ : s ≫ φ = t)
variable (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]
include hφ

theorem WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare :
    (viaResolutionPlusIso K s F).hom ≫ DerivedCategory.Plus.Qh.map
        (F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      (viaResolutionPlusIso L t F).hom := by sorry
