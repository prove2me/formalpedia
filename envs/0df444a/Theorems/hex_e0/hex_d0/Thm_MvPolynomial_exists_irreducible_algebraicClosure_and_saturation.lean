-- Prove2me | Theorems.hex_e0.hex_d0.Thm_MvPolynomial_exists_irreducible_algebraicClosure_and_saturation
-- name    : MvPolynomial.exists_irreducible_algebraicClosure_and_saturation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:19.723476+00:00
-- url     : https://prove2.me/theorems/e0d02b43-89e2-53a2-b06d-1c427409421b
-- title:
--   An absolutely irreducible defining polynomial with bounded saturation
-- statement:
--   Let $A$ be a noetherian domain with fraction field $K$, $L$ a $K$-algebra field with $t_1,\dots,t_d\in L$ algebraically independent over $K$, $\alpha\in L$ algebraic over $K(t)$, and $\bar K\otimes_KL$ a domain. There are $P\in A[T,x_1,\dots,x_d]$ and $a\neq0$ in $A$ such that $P$ is irreducible over $\bar K$, $P(\alpha,t)=0$, and $aQ\in(P)$ for every $Q$ with $Q(\alpha,t)=0$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 27.5 (tag 0559), proof, p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open TensorProduct

theorem MvPolynomial.exists_irreducible_algebraicClosure_and_saturation
    {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field L] [Algebra A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    {d : ℕ} (tL : Fin d → L) (ht : AlgebraicIndependent (FractionRing A) tL) (α : L)
    (hα : ∃ Q : Polynomial (MvPolynomial (Fin d) (FractionRing A)), Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.aeval tL).toRingHom α = 0)
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[FractionRing A] L)) :
    ∃ (P : MvPolynomial (Fin (d + 1)) A) (a : A), a ≠ 0 ∧
      Irreducible (MvPolynomial.map (algebraMap A (AlgebraicClosure (FractionRing A))) P) ∧
      MvPolynomial.aeval (Fin.cons α tL) P = 0 ∧
      ∀ Q : MvPolynomial (Fin (d + 1)) A, MvPolynomial.aeval (Fin.cons α tL) Q = 0 →
        MvPolynomial.C a * Q ∈ Ideal.span {P} := by sorry
