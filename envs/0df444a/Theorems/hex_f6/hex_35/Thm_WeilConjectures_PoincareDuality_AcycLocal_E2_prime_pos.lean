-- Prove2me | Theorems.hex_f6.hex_35.Thm_WeilConjectures_PoincareDuality_AcycLocal_E2_prime_pos
-- name    : WeilConjectures.PoincareDuality.AcycLocal.E2_prime_pos
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:08.202587+00:00
-- url     : https://prove2.me/theorems/f6359bfe-390a-5c79-a836-e08ae770d75f
-- title:
--   Local acyclicity of the affine line in positive degrees
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. For $c$ étale and $v>0$, classes in $H^v$ of the fibres of $c$ followed by $\mathbb A^1_A\to\operatorname{Spec}A$, with coefficients $\mathbb Z/\ell^{\nu+1}$, die locally at $a$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Théorème 2.1, p. 126 (PDF p. 133): smooth morphisms are locally acyclic; proof pp. 127–129 (PDF pp. 134–136). SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Lemme 2.5 and its proof, p. 128 (PDF p. 135): the geometric fibres of Spec A{t} over Spec A are connected, of cohomological dimension ≤ 1 and 1-aspherical. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  [QuasiCompact c] [QuasiSeparated c]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
  (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)
include hA hℓ ha₁ ha₂ hK
omit [QuasiCompact c] [QuasiSeparated c]

theorem WeilConjectures.PoincareDuality.AcycLocal.E2_prime_pos (v : ℕ) (hv : 0 < v) : DiesLocally t (c ≫ piA1 A) a (Lam.{0} ℓ ν) v := by sorry
