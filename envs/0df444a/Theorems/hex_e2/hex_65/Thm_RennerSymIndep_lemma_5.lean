-- Prove2me | Theorems.hex_e2.hex_65.Thm_RennerSymIndep_lemma_5
-- name    : RennerSymIndep.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:54.351627+00:00
-- url     : https://prove2.me/theorems/e26553e6-6c70-5a19-b82b-70fa1a2cfe70
-- title:
--   Lemma 5: the type-class vectors $\Phi_\lambda$ form an orthonormal basis of $\mathrm{Sym}^n(\mathcal H)$, and $\dim\mathrm{Sym}^n(\mathcal H)=|\Lambda^n_d|=\binom{n+d-1}n$
-- statement:
--   Let $\mathcal H=\mathbb C^I$ be $d$-dimensional ($d=|I|$) with an arbitrary orthonormal basis $(\omega_b)_{b\in[d]}$, and let $n\in\mathbb N$. Let $\Lambda^n_d$ be the set of $\lambda\in\mathbb N^d$ with $\sum_b\lambda_b=n$, for $\lambda\in\Lambda^n_d$ let $\mathcal B_\lambda$ be the set of $(b_1,\dots,b_n)\in[d]^n$ with $|\{i:b_i=b\}|=\lambda_b$ for all $b$, and
--   $$\Phi_\lambda:=\sqrt{\frac1{|\mathcal B_\lambda|}}\sum_{b\in\mathcal B_\lambda}\omega_{b_1}\otimes\cdots\otimes\omega_{b_n}.$$
--   Then $\{\Phi_\lambda\}_{\lambda\in\Lambda^n_d}$ is an orthonormal basis of $\mathrm{Sym}^n(\mathcal H)$: it is orthonormal and spans $\mathrm{Sym}^n(\mathcal H)$. In particular $\dim(\mathrm{Sym}^n(\mathcal H))=|\Lambda^n_d|=\binom{n+d-1}{n}$.
--
--   Differences from the source:
--   - reading: ‖Λ^n_d‖ (printed with norm bars) → Fintype.card of Λ^n_d (its cardinality); reason: the dimension of a space with an orthonormal basis indexed by Λ^n_d is its cardinality; ‖·‖ is the paper's notation for the size of a set
--   - encoding: 'is an orthonormal basis of Sym^n(H)' → Orthonormal ℂ Φ ∧ span ℂ (range Φ) = Sym^n(H); reason: an orthonormal family spanning a subspace is an orthonormal basis of it
--   - encoding: [d] = {1, …, d}; binom(n + d − 1, n) → Fin d (labels 0, …, d − 1); (n + d − 1).choose n with natural subtraction; reason: relabelling; the natural subtraction only matters at n = d = 0, where both sides equal 1 (Sym^0 = ℂ, Λ^0_0 = {()})
--   - encoding: a d-dimensional (complex) Hilbert space H, H^{⊗m}, operators on it → H = ℂ^I = EuclideanSpace ℂ I with I a finite type, d = Fintype.card I; H^{⊗m} = EuclideanSpace ℂ (Fin m → I); operators are matrices indexed by Fin m → I; reason: every d-dimensional complex Hilbert space is unitarily isomorphic to ℂ^I with |I| = d, and every clause is invariant under such an isomorphism
-- source:
--   arXiv:quant-ph/0703069v1, Lemma 5, p. 7

import Mathlib
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_d2.hex_8c.Def_RennerSymIndep_TypeClasses

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace RennerSymIndep

/-- Lemma 5 (arXiv:quant-ph/0703069v1, p. 7). Let `H = ℂ^I` be `d`-dimensional (`d = |I|`) with an
orthonormal basis `(ω_b)_{b ∈ [d]}` and let `n ∈ ℕ`. With `Λ^n_d` the tuples `λ ∈ ℕ^d` summing to
`n`, `B_λ` the words `b ∈ [d]^n` of type `λ` and `Φ_λ = √(1/|B_λ|) ∑_{b ∈ B_λ} ω_{b₁} ⊗ ⋯ ⊗ ω_{bₙ}`,
the family `(Φ_λ)_{λ ∈ Λ^n_d}` is an orthonormal basis of `Sym^n(H)` (orthonormal, spanning
`Sym^n(H)`), and `dim Sym^n(H) = |Λ^n_d| = binom(n + d − 1, n)`. -/
theorem lemma_5 {I : Type*} [Fintype I] [DecidableEq I]
    (ω : OrthonormalBasis (Fin (Fintype.card I)) ℂ (EuclideanSpace ℂ I)) (n : ℕ) :
    Orthonormal ℂ (typeVector (n := n) ⇑ω) ∧
      Submodule.span ℂ (Set.range (typeVector (n := n) ⇑ω)) = symSubspace I n ∧
      Module.finrank ℂ (symSubspace I n) = Fintype.card (TypeClass (Fintype.card I) n) ∧
      Fintype.card (TypeClass (Fintype.card I) n) = (n + Fintype.card I - 1).choose n := by sorry

end RennerSymIndep
