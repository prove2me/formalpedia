-- Prove2me | Theorems.hex_ff.hex_7c.Thm_WeilConjectures_CurveTrace_FiniteTorDevissage_exists_chainMap_of_derivedHom
-- name    : WeilConjectures.CurveTrace.FiniteTorDevissage.exists_chainMap_of_derivedHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:49:59.494762+00:00
-- url     : https://prove2.me/theorems/ff7cd57e-189f-5fa4-8d97-36c251b1ab9c
-- title:
--   Every morphism in the derived category of modules over a ring from a bounded complex of projective modules to a complex is the image of a morphism of complexes
-- statement:
--   Let $R$ be a ring, $K$ and $L$ cochain complexes of $R$-modules indexed by $\mathbb Z$ such that the terms of $K$ are projective and $K$ is bounded (`CurveTrace.IsBounded`: its terms are zero outside a finite set of degrees), and $f$ a morphism from the image of $K$ to the image of $L$ in the derived category of $R$-modules.
--
--   Then there is a morphism of complexes $g\colon K\to L$ whose image in the derived category (`DerivedCategory.Q.map g`) is $f$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
set_option autoImplicit false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {R : Type u} [Ring R]
  {K L : CochainComplex (ModuleCat.{v} R) ℤ}
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem WeilConjectures.CurveTrace.FiniteTorDevissage.exists_chainMap_of_derivedHom [∀ i, Module.Projective R (K.X i)]
    (hK : WeilConjectures.CurveTrace.IsBounded K) (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by sorry
