-- Prove2me | Theorems.hex_e6.hex_92.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_tensor_of_not_mem
-- name    : WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_not_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:26.019408+00:00
-- url     : https://prove2.me/theorems/e692e4d9-217d-5e9e-b178-2a76579a5c9e
-- title:
--   Base change of the normalization stays étale off a divisor
-- statement:
--   Let $A\to B$ with $A$ a domain, $B_F$ the localization of $B$ at the nonzero elements of $A$, $E$ finite étale over $B_F$ with the integral closure $C$ of $B$ in $E$ finite over $B$ and étale over $B$ at primes not containing $f\in A\setminus0$, and $B\to B_2$ with $B_2$ a noetherian integrally closed domain, $A\to B_2$ injective. Then the integral closure of $B_2$ in $B_2\otimes_BE$ is étale over $B_2$ at every prime not containing $f$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 147.2 (tag 03GE), p. 396. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped nonZeroDivisors TensorProduct

theorem WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_not_mem (A B BF E B₂ : Type) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [CommRing BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing E] [Algebra B E] [Algebra BF E] [IsScalarTower B BF E] [Module.Finite BF E]
    [Algebra.Etale BF E] [Module.Finite B (integralClosure B E)]
    [CommRing B₂] [IsDomain B₂] [IsNoetherianRing B₂] [IsIntegrallyClosed B₂] [Algebra B B₂]
    [Algebra A B₂] [IsScalarTower A B B₂] [FaithfulSMul A B₂] (f : A) (hf0 : f ≠ 0)
    (hf : ∀ (P : Ideal (integralClosure B E)) [P.IsPrime],
      algebraMap B (integralClosure B E) (algebraMap A B f) ∉ P → Algebra.IsEtaleAt B P)
    (Q : Ideal (integralClosure B₂ (B₂ ⊗[B] E))) [Q.IsPrime]
    (hQ : algebraMap B₂ (integralClosure B₂ (B₂ ⊗[B] E)) (algebraMap A B₂ f) ∉ Q) :
    Algebra.IsEtaleAt B₂ Q := by sorry
