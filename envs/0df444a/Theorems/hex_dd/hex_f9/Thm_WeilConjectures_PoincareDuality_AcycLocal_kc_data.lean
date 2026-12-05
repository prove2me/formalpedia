-- Prove2me | Theorems.hex_dd.hex_f9.Thm_WeilConjectures_PoincareDuality_AcycLocal_kc_data
-- name    : WeilConjectures.PoincareDuality.AcycLocal.kc_data
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:36.441067+00:00
-- url     : https://prove2.me/theorems/ddf935bb-0437-516f-8e17-677f6ca96bd8
-- title:
--   A finite extension of the base making a point rational
-- statement:
--   For $\varphi:A\to K$ with $K$ algebraic over $A$, there are a monic $g\in A[X]$ with $A[X]/(g)$ henselian local, noetherian with separably closed residue field, a finite extension $K_1/K$ and $\varphi_1:A[X]/(g)\to K_1$ extending $\varphi$ with $K_1$ algebraic over $A[X]/(g)$, with the compatibilities used in the reduction.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), proof of Théorème 2.1, pp. 127–128 (PDF pp. 134–135): reduction to a rational point of the fibre and to the henselization of an algebra of finite type over ℤ. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Henselization
variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))
variable [hPm : (Px a).IsMaximal] (hPc : (Px a).comap C = maximalIdeal A)
include hPc

theorem WeilConjectures.PoincareDuality.AcycLocal.kc_data {K : Type} [Field K] (φ : A →+* K) (hφ : IsAlgOver φ) :
    ∃ (g : A[X]) (_ : g.Monic) (_ : HenselianLocalRing (A1 g)) (_ : IsNoetherianRing (A1 g))
      (_ : IsSepClosed (ResidueField (A1 g))) (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁)
      (_ : Module.Finite K K₁) (φ₁ : A1 g →+* K₁)
      (_ : φ₁.comp (algebraMap A (A1 g)) = (algebraMap K K₁).comp φ) (_ : IsAlgOver φ₁),
      letI := (tBase (A1 g) (maximalIdeal (A1 g))).toAlgebra; letI := φ₁.toAlgebra
      letI : Algebra A (OSh a) := (baseOSh a).toAlgebra; letI : Algebra A K := φ.toAlgebra
      letI : Algebra A K₁ := ((algebraMap K K₁).comp φ).toAlgebra
      ∃ (χ : OSh a ⊗[A] K →+* THens (A1 g) (maximalIdeal (A1 g)) ⊗[A1 g] K₁)
        (lam : THens (A1 g) (maximalIdeal (A1 g)) ⊗[A1 g] K₁ →+* OSh a ⊗[A] K₁),
        ∀ x, lam (χ x) = tensorRight (OSh a) φ K₁ x := by sorry
