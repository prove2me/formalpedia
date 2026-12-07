-- Prove2me | Theorems.hex_f4.hex_f5.Thm_WeilConjectures_CurveTrace_FiniteHom_comparison_transformation_composite_map
-- name    : WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:52:18.525483+00:00
-- url     : https://prove2.me/theorems/f4f51e8b-7441-5c9c-8766-2a570f34896f
-- title:
--   The comparison isomorphisms of the equivariant Hom functor with additive left exact functors are compatible with a natural transformation to a composite functor and an equivariant morphism
-- statement:
--   Let $C$, $D$, $E$ be abelian categories, $G$ a finite monoid, $M$ a finite abelian group, $\sigma\colon G\to\operatorname{End}(M)$ a monoid homomorphism to the additive endomorphisms of $M$, $F\colon C\to D$, $T\colon C\to E$, $S\colon E\to D$ additive functors preserving finite limits, $\alpha\colon F\to S\circ T$ a natural transformation, $A$ an object of $C$ with an action of $G$ (an object of `Action C G`), $B$ an object of $E$ with an action of $G$, and $t\colon T(A)\to B$ an equivariant morphism. Write $\mathcal H$ for the functor `FiniteHom.functor σ` (the object of additive $G$-equivariant maps from $M$), and $\kappa_F$ for the isomorphism `FiniteHom.comparisonIso σ F A`$\colon F(\mathcal H(A))\cong\mathcal H(F(A))$.
--
--   Then the composite of $\alpha_{\mathcal H(A)}$, of $S$ applied to $\kappa_T$ followed by $\mathcal H(t)$, and of `comparisonIso σ S B` equals $\kappa_F$ followed by $\mathcal H$ applied to the composite of `FiniteHom.actionTransformation α A`, of the component at $A$ of `Functor.mapActionComp G T S`, and of $S(t)$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_4f.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FiniteHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] comp_preservesFiniteLimits
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)
  (F : C ⥤ D) (T : C ⥤ E) (S : E ⥤ D)
  [F.Additive] [T.Additive] [S.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits T] [PreservesFiniteLimits S]
  (α : F ⟶ T ⋙ S) (A : Action C G) (B : Action E G)
  (t : (T.mapAction G).obj A ⟶ B)

theorem WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite_map :
    (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
      S.map ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map t)) ≫ (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S B).hom =
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map
      ((WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A ≫ (Functor.mapActionComp G T S).hom.app A) ≫
        (S.mapAction G).map t) := by sorry
