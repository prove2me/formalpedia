-- Prove2me | Theorems.hex_df.hex_b4.Thm_WeilConjectures_Etale_pullback_picEquivH1Gm
-- name    : WeilConjectures.Etale.pullback_picEquivH1Gm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:53:59.644325+00:00
-- url     : https://prove2.me/theorems/dfb423d7-8020-5c72-a9c7-1d3dd85840fa
-- title:
--   For a semilinear isomorphism of smooth proper curves over algebraically closed fields, the identification of divisor classes with $H^1(\mathbb G_m)$ is compatible with pullback and transport
-- statement:
--   Let $Y$ and $Y'$ be integral schemes with compact underlying spaces, $\theta\colon Y'\to Y$ an isomorphism, $K$ and $K'$ fields that are separably closed and algebraically closed, $c\colon Y\to\operatorname{Spec}K$ and $c'\colon Y'\to\operatorname{Spec}K'$ proper morphisms, smooth of relative dimension $1$, and $\rho\colon K\cong K'$ a ring isomorphism such that $c\circ\theta$ equals $c'$ followed by the morphism $\operatorname{Spec}K'\to\operatorname{Spec}K$ induced by $\rho$ ($h_{\theta c}$). Regard the function fields as extensions of $K$ and $K'$ (`Etale.ffAlg`), and let $P$ be an element of the divisor class group `AlgebraicCurve.Pic` of the function field of $Y$ over $K$.
--
--   Then the pullback in étale cohomology `Etale.pullbackCoeff θ (Etale.betaGm θ) 1`$\colon H^1(Y,\mathbb G_m)\to H^1(Y',\mathbb G_m)$, applied to `Etale.picEquivH1Gm c P`, equals `Etale.picEquivH1Gm c'` of the transported class `Curve.picTransport ρ (Etale.psiFF θ) _ P`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']
variable [IsAlgClosed K] [IsAlgClosed K'] [IsProper c] [IsProper c'] [CompactSpace Y]
  [CompactSpace Y']

theorem WeilConjectures.Etale.pullback_picEquivH1Gm (P : @AlgebraicCurve.Pic K Y.functionField _ _ (WeilConjectures.Etale.ffAlg c)) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    WeilConjectures.Etale.pullbackCoeff θ (WeilConjectures.Etale.betaGm θ) 1 (WeilConjectures.Etale.picEquivH1Gm c P) =
      WeilConjectures.Etale.picEquivH1Gm c' (WeilConjectures.Curve.picTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) P) := by sorry
