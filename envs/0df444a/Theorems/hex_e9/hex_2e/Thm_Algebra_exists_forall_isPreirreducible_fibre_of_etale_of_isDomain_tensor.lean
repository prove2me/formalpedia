-- Prove2me | Theorems.hex_e9.hex_2e.Thm_Algebra_exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor
-- name    : Algebra.exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:59.90138+00:00
-- url     : https://prove2.me/theorems/e92e9137-e005-57cf-87c3-e88b6e061c4e
-- title:
--   Irreducible fibres over an open of the base, on an étale chart
-- statement:
--   Let $A$ be a noetherian domain with fraction field $K$, $B$ an $A$-algebra and $t_1,\dots,t_d\in B$ with $A[x_1,\dots,x_d]\to B$, $x_i\mapsto t_i$, étale, and assume $\bar K\otimes_AB$ is a domain. There are nonzero $a\in A$, $b\in B$ such that for every prime $\mathfrak p$ of $A$ not containing $a$, the set of primes of $B$ over $\mathfrak p$ not containing $b$ is preirreducible.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 27.5 (tag 0559), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open TensorProduct

theorem Algebra.exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor
    {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    {d : ℕ} (t : Fin d → B) (ht : (MvPolynomial.aeval (R := A) t).toRingHom.Etale)
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ ∀ p : PrimeSpectrum A, a ∉ p.asIdeal →
      IsPreirreducible {Q : PrimeSpectrum B | PrimeSpectrum.comap (algebraMap A B) Q = p ∧
        b ∉ Q.asIdeal} := by sorry
