-- Prove2me | Theorems.hex_df.hex_6e.Thm_WeilConjectures_Etale_exists_etale_ratPt
-- name    : WeilConjectures.Etale.exists_etale_ratPt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:44:48.817149+00:00
-- url     : https://prove2.me/theorems/df6e1507-6715-5acf-b0ac-f6a041804457
-- title:
--   Rational points after an étale extension over a separably closed point
-- statement:
--   For $A\to B$ finite, $\Omega$ separably closed and étale $B$-algebras $C_q$ with primes $Q_q$ over the primes $q$ of $B$ above $\ker(A\to\Omega)$, there is an étale $A$-algebra over which the residue fields of the $Q_q$ become rational.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct Polynomial
universe u v
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem WeilConjectures.Etale.exists_etale_ratPt {Ω : Type v} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (φ : A₁ →ₐ[A] Ω), ∀ (q₁ : Ideal (A₁ ⊗[A] B)) [q₁.IsPrime],
        q₁.comap (algebraMap A₁ (A₁ ⊗[A] B)) = RingHom.ker φ.toRingHom →
        ∃ ψ : C (q₁.comap (algebraMap B (A₁ ⊗[A] B))) →+* q₁.ResidueField,
          ψ.comp (algebraMap B _) = (algebraMap (A₁ ⊗[A] B) q₁.ResidueField).comp
            (algebraMap B (A₁ ⊗[A] B)) := by sorry
