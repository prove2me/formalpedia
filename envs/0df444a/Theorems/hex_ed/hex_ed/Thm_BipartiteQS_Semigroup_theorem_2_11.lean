-- Prove2me | Theorems.hex_ed.hex_ed.Thm_BipartiteQS_Semigroup_theorem_2_11
-- name    : BipartiteQS.Semigroup.theorem_2_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:12.103411+00:00
-- url     : https://prove2.me/theorems/eded8966-9439-5451-8623-4da8c031408c
-- title:
--   Theorem 2.11 — for a reductive linear algebraic group acting polynomially on $V$ and preserving $I$, $(S(V)/I)^G$ is finitely generated
-- statement:
--   Let $G\subseteq GL(\mathbb C^N)$ be a reductive linear algebraic group acting polynomially (regularly) on $V=\mathbb C^q$ by $\sigma$, hence on $S(V)=\mathbb C[x_1,\dots,x_q]$ by $(g\cdot p)(x)=p(\sigma(g)^{-1}x)$, and preserving an ideal $I$ of $S(V)$. Then $(S(V)/I)^G$ is finitely generated: there are $\varphi_1,\dots,\varphi_p\in(S(V)/I)^G$ such that every $\varphi\in(S(V)/I)^G$ is a polynomial in $\varphi_1,\dots,\varphi_p$ with complex coefficients.
--
--   Differences from the source:
--   - generalization: G acting polynomially on V → σ : G → M_q(ℂ) a homomorphism whose matrix entries are regular on G (polynomials in the entries of g and det(g)⁻¹); reason: polynomial entries are regular (N = 0); the cited Springer Thm 2.4.9 covers rational G-modules; in the application G = SL(m) × SL(n), where det = 1
--   - encoding: action of G on S(V) induced from V; (S(V)/I)^G → g · p = p(σ(g)⁻¹ x) by substitution xᵢ ↦ ∑ⱼ σ(g⁻¹)ᵢⱼ xⱼ; φ invariant iff g · p ∈ φ for every representative p and every g; reason: the thesis does not fix the formula; this is the standard contragredient action on polynomial functions, and its invariants are those of any equivalent convention
--   - encoding: linear algebraic group; reductive (p. 43) → subgroup of GL(ℂ^N) cut out by polynomials in the entries; every finite-dimensional regular representation has invariant complements to invariant subspaces; reason: these are the page's definitions
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.11, p. 43

import Mathlib
import Definitions.hex_de.hex_15.Def_BipartiteQS_Semigroup_AlgGroups

set_option autoImplicit false

namespace BipartiteQS.Semigroup

/-- **Theorem 2.11** (pp. 43–44, cited from [Spr77, Thm 2.4.9]). Let `G ⊆ GL(ℂ^N)` be a reductive
linear algebraic group acting polynomially (regularly) on `V = ℂ^q`, hence on
`S(V) = ℂ[x₁, …, x_q]`, and preserving an ideal `I` of `S(V)`. Then `(S(V)/I)^G` is finitely
generated: there are invariants `φ₁, …, φ_p` such that every invariant is a polynomial in them
with complex coefficients. -/
theorem theorem_2_11 {N q : ℕ} (G : Subgroup (GLd N)) (hG : IsLinearAlgebraicGroup G)
    (hred : IsReductive G) (σ : G →* Matrix (Fin q) (Fin q) ℂ) (hσ : IsRegularRepOn G σ)
    (I : Ideal (MvPolynomial (Fin q) ℂ))
    (hI : ∀ (g : G) (p : MvPolynomial (Fin q) ℂ), p ∈ I → polyAct σ g p ∈ I) :
    ∃ s : Finset (MvPolynomial (Fin q) ℂ ⧸ I), (∀ φ ∈ s, IsInvariantClass σ I φ) ∧
      ∀ φ : MvPolynomial (Fin q) ℂ ⧸ I, IsInvariantClass σ I φ →
        φ ∈ Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin q) ℂ ⧸ I)) := by sorry

end BipartiteQS.Semigroup
