-- Prove2me | Theorems.hex_e5.hex_ee.Thm_EmbSelfTest_proposition_2_5
-- name    : EmbSelfTest.proposition_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:29.745338+00:00
-- url     : https://prove2.me/theorems/e5eeb0e3-6ed5-5d36-a5ef-293306867ecb
-- title:
--   Proposition 2.5 — uniqueness among pure optimal states suffices (corrected: clause (3) for the game element)
-- statement:
--   Let $S$ be the state space of $\mathcal A^{(X,A)}_{POVM}\otimes_{\max}\mathcal A^{(Y,B)}_{POVM}$, $F=F^*$ in this algebra, $\lambda=\max_{f\in S}f(F)$, and let $\hat f$ be a state such that every pure state $f$ with $f(F)=\lambda$ equals $\hat f$. Then:
--   1. $\hat f(F)=\lambda$ and every state $f$ with $f(F)=\lambda$ equals $\hat f$ ($\hat f$ is the unique optimal state of $F$);
--   2. the correlation $\hat p(a,b\mid x,y)=\hat f(m^x_a\otimes n^y_b)$ is the unique optimal correlation for $\lambda$: every state $f$ with $f(F)=\lambda$ has $f(m^x_a\otimes n^y_b)=\hat f(m^x_a\otimes n^y_b)$;
--   3. if $F=\sum_{x,y,a,b}c(a,b,x,y)\,m^x_a\otimes n^y_b$ for real coefficients $c$ (a game element, e.g. $c=\mu V$), then $\hat f$ is the unique state realizing $\hat p$.
--
--   Differences from the source:
--   - correction: clause (3) 'Moreover, f̂ is the unique state in S realizing p̂' for every self-adjoint F → clause (3) under the added hypothesis F = Σ c(a,b,x,y) m^x_a ⊗ n^y_b with real coefficients c; reason: false as printed: for |X| = |Y| = |B| = 1, A = {0,1}, C*(m) ≅ C([0,1]) and F = −(m − 1/2)² has λ = 0 attained only at the pure state δ_{1/2}, p̂(0) = 1/2, but (δ_0 + δ_1)/2 also realizes p̂; the proof step "any state realizing p̂ obtains λ" (p. 8) needs f(F) to be a function of the correlation, and p. 7 introduces the result for "the game functional". Excluded: self-adjoint F outside the span of the m^x_a n^y_b (clauses (1)–(2) keep every F)
--   - reading: 'p̂ is the unique optimal commuting operator correlation for λ' → every state f with f(F) = λ has f(m^x_a ⊗ n^y_b) = f̂(m^x_a ⊗ n^y_b); reason: for a general F a correlation is optimal for λ when it is induced by a maximizing state (proof, p. 8: "every optimal correlation is induced by a state in F")
--   - encoding: λ = max_{f∈S} f(F) → stateSup F = sSup {Re f(F) : f state}; reason: the maximum is attained (weak-* compactness, p. 8) and f(F) is real for self-adjoint F
--   - encoding: pure state → extreme point of the convex set of states; reason: standard definition, not spelled out in the paper
--   - encoding: the universal C*-algebra A_POVM^(X,A) ⊗max A_POVM^(Y,B) with generators m^x_a ⊗ 1, 1 ⊗ n^y_b → any unital C*-algebra (C, m, n) with the universal property IsPOVMMaxTensor (commuting POVM families, universal for commuting POVM pairs in unital C*-algebras of the same universe); m^x_a ⊗ n^y_b = m^x_a n^y_b; reason: Mathlib has no universal C*-algebras or maximal tensor products; any two presentations are canonically isomorphic, so no instance changes
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Proposition 2.5, p. 8

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg

namespace EmbSelfTest

universe u

/-- Proposition 2.5 (arXiv:2609.38083v2, p. 8), corrected in clause (3). Let `(C, m, n)` be
`A_POVM^(X,A) ⊗_max A_POVM^(Y,B)`, `F = F^*` in it, `λ = max_{f ∈ S} f(F)`, and let `f̂` be a
state such that every pure state `f` with `f(F) = λ` equals `f̂`. Then
(1) `f̂` is the unique optimal state of `F` (`f̂(F) = λ`, and every state `f` with `f(F) = λ` is
`f̂`);
(2) `p̂(a, b | x, y) = f̂(m^x_a ⊗ n^y_b)` is the unique optimal commuting operator correlation for
`λ`: every state `f` with `f(F) = λ` has `f(m^x_a ⊗ n^y_b) = f̂(m^x_a ⊗ n^y_b)`;
(3) if `F = Σ c(a, b, x, y) m^x_a ⊗ n^y_b` is a game element (real coefficients), `f̂` is the
unique state realizing `p̂`. -/
theorem proposition_2_5 {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (C : Type u) [CStarAlgebra C] (m : X → A → C) (n : Y → B → C)
    (hC : IsPOVMMaxTensor C m n) (F : C) (hF : IsSelfAdjoint F) (fhat : C →ₗ[ℂ] ℂ)
    (hfhat : ExactEmbezzlement.IsState fhat)
    (hpure : ∀ f : C →ₗ[ℂ] ℂ, IsPureState f → (f F).re = stateSup F → f = fhat) :
    ((fhat F).re = stateSup F ∧
      ∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f → (f F).re = stateSup F → f = fhat) ∧
    (∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f → (f F).re = stateSup F →
      ∀ x y a b, f (m x a * n y b) = fhat (m x a * n y b)) ∧
    (∀ c : A → B → X → Y → ℝ, F = ∑ x, ∑ y, ∑ a, ∑ b, (c a b x y : ℂ) • (m x a * n y b) →
      ∀ f : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState f →
        (∀ x y a b, f (m x a * n y b) = (stateCorr fhat m n a b x y : ℂ)) → f = fhat) := by sorry

end EmbSelfTest
