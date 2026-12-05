-- Prove2me | Theorems.hex_f2.hex_c4.Thm_AlgebraicGeometry_exists_affine_projective_compactification
-- name    : AlgebraicGeometry.exists_affine_projective_compactification
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:29.914542+00:00
-- url     : https://prove2.me/theorems/f2c40d6d-7f9a-532e-a398-93b597488901
-- title:
--   An affine variety is open in its projective closure
-- statement:
--   Let $k$ be algebraically closed and $X$ an integral affine scheme of finite type over $k$. There are $n$, a closed immersion $e:X\to\mathbb A^n_k$ over $k$ and the open immersion $\mathbb A^n_k\to\mathbb P^n_k$ onto the basic open $D_+(T_n)$, compatible with the projections to $\operatorname{Spec}k$, such that the scheme-theoretic image $Z$ of $X$ in $\mathbb P^n_k$ is integral, $Z\to\mathbb P^n_k$ is a closed immersion whose image is the closure of $X$, and $X\to Z$ is an open immersion.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.exists_affine_projective_compactification
    (k : Type u) [instField : Field k] [instAlgClosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [instIntegral : IsIntegral X] [instAffine : IsAffine X]
    [instFiniteType : LocallyOfFiniteType f] :
    ∃ (n : ℕ)
      (chart : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k))),
      IsOpenImmersion chart ∧
      Set.range chart =
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
          (MvPolynomial.X (Fin.last n)) : Set
            (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))) ∧
      chart ≫ ProjSpace.π k n = (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ∧
      IsClosedImmersion e ∧
      e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      IsOpenImmersion (e ≫ chart).toImage ∧
      IsIntegral (e ≫ chart).image ∧
      IsClosedImmersion (e ≫ chart).imageι ∧
      Set.range (e ≫ chart).imageι = closure (Set.range (e ≫ chart)) := by sorry
