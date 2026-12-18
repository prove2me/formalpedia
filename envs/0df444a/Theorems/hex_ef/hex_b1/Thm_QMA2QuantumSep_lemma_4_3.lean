-- Prove2me | Theorems.hex_ef.hex_b1.Thm_QMA2QuantumSep_lemma_4_3
-- name    : QMA2QuantumSep.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:38.140618+00:00
-- url     : https://prove2.me/theorems/efb108d0-39da-5909-bc35-1e4f69120040
-- title:
--   Lemma 4.3: every real local-unitary invariant polynomial of degree $\le L$ is a univariate $g$ of degree $\le4L$ on $\{\Pi^-_d\}\cup\{\Pi^+_d\}$
-- statement:
--   Let $G$ be a real, local-unitary invariant polynomial of degree at most $L$ on operators acting on $\mathbb C^D\otimes\mathbb C^D$: a polynomial in the entries of $X$ with $G((U\otimes V)X(U\otimes V)^\dagger)=G(X)$ for all $X$ and all $U,V\in U(D)$, real-valued on every real orthogonal projector $X$ (the weakest reading of "real"). Then there is $g\in\mathbb R[x]$ of degree at most $4L$ such that $g(d)=G(\Pi^-_d)$ for every integer $4\le d\le\sqrt D$, $g(-d)=G(\Pi^+_d)$ for every integer $1\le d\le\sqrt D$, and $g(-1)=G(\psi\otimes\phi)$ for every rank-one product projector $\psi\otimes\phi$ on $\mathbb C^D\otimes\mathbb C^D$. Here $\Pi^\pm_d$ (local dimension $d^2\le D$) is zero-padded into $\mathbb C^D\otimes\mathbb C^D$.
--
--   Differences from the source:
--   - generalization: 'a real … polynomial' G (real coefficients, or real values on Hermitian operators or on projectors) → G ∈ ℂ[entries of X] whose value at every real orthogonal projector X (Hermitian, idempotent, real entries) is real; reason: each reading of "real" implies this hypothesis, so the Lean statement specializes to the lemma under every reading; it is what the proof uses (Π^±_d and, up to local unitaries, ψ ⊗ ϕ are real orthogonal projectors)
--   - reading: projectors on 'the first d dimensions of a pair of √D-dimensional subspace' (p. 13) → Π^±_d on the first d² coordinates of ℂ^D on each side (padOp); reason: D need not be a perfect square; both are local isometric embeddings, and G is local-unitary invariant, so G takes the same values on both
--   - encoding: integers d with d ≤ √D; degree of G → naturals d with d * d ≤ D; MvPolynomial.totalDegree G ≤ L; reason: equivalent for d ≥ 0
--   - encoding: G(X) → MvPolynomial.eval of G at the entries X_{(a,b),(a',b')}; reason: a polynomial in the entries of X
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Lemma 4.3, p. 13

import Mathlib
import Definitions.hex_f4.hex_e7.Def_QMA2QuantumSep_Projectors

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Lemma 4.3 (arXiv:2609.02865v1, p. 13). Let `G` be a real, local-unitary invariant polynomial of
degree at most `L` on operators acting on `ℂ^D ⊗ ℂ^D`. Then there is `g ∈ ℝ[x]` of degree at most
`4L` such that `g(d) = G(Π⁻_d)` for every integer `4 ≤ d ≤ √D`, `g(−d) = G(Π⁺_d)` for every integer
`1 ≤ d ≤ √D`, and `g(−1) = G(ψ ⊗ ϕ)` for every rank-one product projector `ψ ⊗ ϕ` on `ℂ^D ⊗ ℂ^D`.

Here `G` is a polynomial in the entries `X_{(a,b),(a',b')}` of `X`; "local-unitary invariant" is
`G((U ⊗ V) X (U ⊗ V)†) = G(X)` for all `X` and all `U, V ∈ U(D)`; "real" is assumed in its weakest
form: `G` takes real values on real orthogonal projectors (implied by real coefficients, by real
values on Hermitian operators, and by real values on projectors). `Π^±_d` (local dimension `d²`, `d² ≤ D`) is zero-padded into
`ℂ^D ⊗ ℂ^D` along the fixed local embedding of `padOp`. -/
theorem lemma_4_3 (D L : ℕ) (G : MvPolynomial ((Fin D × Fin D) × (Fin D × Fin D)) ℂ)
    (hdeg : G.totalDegree ≤ L)
    (hinv : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (fun e => luConj U V X e.1 e.2) G = MvPolynomial.eval (fun e => X e.1 e.2) G)
    (hreal : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, X.IsHermitian → X * X = X →
      (∀ i j, (X i j).im = 0) → (MvPolynomial.eval (fun e => X e.1 e.2) G).im = 0) :
    ∃ g : Polynomial ℝ, g.natDegree ≤ 4 * L ∧
      (∀ d : ℕ, 4 ≤ d → d * d ≤ D →
        ((g.eval (d : ℝ) : ℝ) : ℂ) = MvPolynomial.eval (fun e => padOp d D (piMinus d) e.1 e.2) G) ∧
      (∀ d : ℕ, 1 ≤ d → d * d ≤ D →
        ((g.eval (-(d : ℝ)) : ℝ) : ℂ) = MvPolynomial.eval (fun e => padOp d D (piPlus d) e.1 e.2) G) ∧
      (∀ ψ ϕ : Fin D → ℂ, IsUnitVec ψ → IsUnitVec ϕ →
        ((g.eval (-1) : ℝ) : ℂ) = MvPolynomial.eval (fun e => prodProj ψ ϕ e.1 e.2) G) := by sorry

end QMA2QuantumSep
