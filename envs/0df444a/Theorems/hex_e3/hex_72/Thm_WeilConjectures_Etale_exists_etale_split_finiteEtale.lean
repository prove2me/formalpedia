-- Prove2me | Theorems.hex_e3.hex_72.Thm_WeilConjectures_Etale_exists_etale_split_finiteEtale
-- name    : WeilConjectures.Etale.exists_etale_split_finiteEtale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:10.714263+00:00
-- url     : https://prove2.me/theorems/e3723757-5810-568b-8e70-04c06d892323
-- title:
--   A finite étale algebra splits after an étale extension of the base
-- statement:
--   Let $A\to B$ be finite étale and $\Omega$ an algebraically closed $A$-algebra (universe $u$). There are an étale $A$-algebra $R$ with an $A$-algebra map $R\to\Omega$, orthogonal idempotents $E_1,\dots,E_n$ of $R\otimes_AB$ summing to $1$, and $R$-algebra retractions $\tau_i:R\otimes_AB\to R$ with $\tau_i(z)=0\iff E_iz=0$; thus $R\otimes_AB\cong R^n$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 3200000`.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 18.3 (tag 04HN): a finite étale morphism splits into a disjoint union of isomorphisms over an étale neighbourhood, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  [Algebra.Etale A B] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem WeilConjectures.Etale.exists_etale_split_finiteEtale :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.Etale A R) (_ : R →ₐ[A] Ω)
      (n : ℕ) (E : Fin n → R ⊗[A] B) (τ : Fin n → (R ⊗[A] B →ₐ[R] R)),
      (∀ i j, i ≠ j → E i * E j = 0) ∧ ∑ i, E i = 1 ∧ (∀ i, IsIdempotentElem (E i)) ∧
      ∀ i z, τ i z = 0 ↔ E i * z = 0 := by sorry
