-- Prove2me | Theorems.hex_ea.hex_12.Thm_SteeringCondExp_lemma_5
-- name    : SteeringCondExp.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:39.514487+00:00
-- url     : https://prove2.me/theorems/ea126da4-1ef0-5ff4-93de-5c0e69bdc9ac
-- title:
--   Lemma 5 — lifting below $\varphi$ ⇔ the Petz dual maps $[0,1]$ onto $[0,1]$
-- statement:
--   Let $\alpha:(N,\varphi)\to(M,\omega)$ be a state-preserving normal unital positive map between JBW\*-algebras with $\omega$ and $\varphi$ faithful, and $\beta$ its Petz dual. Equivalent: (a) for every normal $0\le\varphi_1\le\varphi$ there is a normal $0\le\omega_1\le\omega$ with $\varphi_1=\omega_1\circ\alpha$; (b) $\beta$ maps $[0,1]_M$ onto $[0,1]_N$.
--
--   Differences from the source:
--   - encoding: JBW*-algebra with separable predual [58] → JBWStarAlgebra: complex Banach Jordan *-algebra with unit, JB*-norm axioms and a closed separable subspace of the dual whose evaluation map is a bijective isometry onto the dual of that subspace; reason: a JBW*-algebra is a JB*-algebra that is a dual Banach space; its predual is unique
--   - encoding: normal (ultraweakly continuous) map between JBW*-algebras → f ∘ α ∈ N_* for every f ∈ M_* (IsNormalMap); reason: a bounded map is weak*-continuous iff its adjoint preserves the preduals; positive unital maps are bounded
--   - encoding: Petz dual β = Γ_ϕ⁻¹ ∘ α_* ∘ Γ_ω (18) built from the self-polar forms s_ω, s_ϕ [63, 64] → IsPetzDual α β ϕ ω: there are self-polar forms s_ω, s_ϕ with Γ(1) = ω, ϕ such that s_ω(x, α y) = s_ϕ(β x, y) (20); reason: existence and uniqueness of self-polar forms are quoted by the paper [63, 64]; with them (20) characterizes the Petz dual
--   - reading: 0 ≤ ϕ₁ ≤ ϕ, 0 ≤ ω₁ ≤ ω → normal positive functionals (elements of the preduals); reason: the proof rephrases (a) through the pre-adjoint α_* on [0, ω] ⊂ M_*; Theorem 3 (b) states it in N_*, M_*
-- source:
--   arXiv:2608.10783v1, Lemma 5, p. 12 (PDF page 12)

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

namespace SteeringCondExp

/-- Lemma 5 (arXiv:2608.10783v1, p. 12): let `α : (N, ϕ) → (M, ω)` be a state-preserving normal
unital positive map between JBW*-algebras with `ω`, `ϕ` faithful, and `β` its Petz dual. Then
(a) for every normal `0 ≤ ϕ₁ ≤ ϕ` there is a normal `0 ≤ ω₁ ≤ ω` with `ϕ₁ = ω₁ ∘ α`
iff (b) `β` maps `[0, 1]_M` onto `[0, 1]_N`. -/
theorem lemma_5 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
    (ϕ : N → ℂ) (ω : M → ℂ) (hϕ : IsNormalState ϕ) (hω : IsNormalState ω)
    (hϕf : IsFaithfulFun ϕ) (hωf : IsFaithfulFun ω)
    (α : N →ₗ[ℂ] M) (hα : IsNUP α) (hαs : IsStatePreserving α ϕ ω)
    (β : M →ₗ[ℂ] N) (hβ : IsPetzDual α β ϕ ω) :
    (∀ ϕ₁ : N → ℂ, IsNormalPosFun ϕ₁ → FunLE ϕ₁ ϕ →
      ∃ ω₁ : M → ℂ, IsNormalPosFun ω₁ ∧ FunLE ω₁ ω ∧ ∀ y, ω₁ (α y) = ϕ₁ y) ↔
    β '' unitInterval M = unitInterval N := by sorry

end SteeringCondExp
