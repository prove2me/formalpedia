-- Prove2me | Theorems.hex_e8.hex_5b.Thm_HarrowThesis_DualPairs_schur_duality
-- name    : HarrowThesis.DualPairs.schur_duality
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:15.218211+00:00
-- url     : https://prove2.me/theorems/e85b0996-33b8-5882-b402-65902df2d91e
-- title:
--   Schur duality — (ℂ^d)^{⊗n} ≅ ⊕_{λ∈I_{d,n}} Q^d_λ ⊗ P_λ under U_d × S_n, with irreducible, pairwise inequivalent factors
-- statement:
--   For all $d,n\ge0$, there exists a basis $|\lambda\rangle|q_\lambda\rangle|p_\lambda\rangle^{\rm Sch}$ of $(\mathbb C^d)^{\otimes n}$ (the Schur basis) which simultaneously decomposes the actions of $P(s)$ and $Q(U)$ into irreps,
--   $$Q(U)|\lambda\rangle|q_\lambda\rangle|p_\lambda\rangle^{\rm Sch}=|\lambda\rangle\big(q^d_\lambda(U)|q_\lambda\rangle\big)|p_\lambda\rangle^{\rm Sch},\qquad P(s)|\lambda\rangle|q_\lambda\rangle|p_\lambda\rangle^{\rm Sch}=|\lambda\rangle|q_\lambda\rangle\big(p_\lambda(s)|p_\lambda\rangle\big)^{\rm Sch},$$
--   so that $(\mathbb C^d)^{\otimes n}\overset{\mathcal U_d\times\mathcal S_n}{\cong}\bigoplus_{\lambda\in\mathcal I_{d,n}}\mathcal Q^d_\lambda\otimes\mathcal P_\lambda$. That is, there is a unitary $U_{\rm Sch}$ with $U_{\rm Sch}Q(U)P(s)U_{\rm Sch}^\dagger=\bigoplus_{\lambda\in\mathcal I_{d,n}}q^d_\lambda(U)\otimes p_\lambda(s)$ for all $U\in\mathcal U_d$, $s\in\mathcal S_n$; each $q^d_\lambda$ is an irrep of $\mathcal U_d$ and each $p_\lambda$ an irrep of $\mathcal S_n$; and distinct $\lambda\in\mathcal I_{d,n}$ label inequivalent irreps of $\mathcal U_d$ and inequivalent irreps of $\mathcal S_n$.
--
--   Differences from the source:
--   - encoding: the irreps $\mathcal Q^d_\lambda$, $\mathcal P_\lambda$ labelled by $\lambda$ → the published Young-symmetrizer Schur and Specht modules, with matrices in fixed orthonormal bases; the Schur basis → the rows of a unitary matrix $U_{\rm Sch}$; reason: §5.3.1 (pp. 122–123) describes $\mathcal Q^d_\lambda$ and $\mathcal P_\lambda$ by Young symmetrizers, which fixes the labelling; the bases of $\mathcal Q^d_\lambda$, $\mathcal P_\lambda$ are arbitrary (p. 121).
--   - reading: "decomposes … into irreps" with $\lambda$ labelling irreps of $\mathcal S_n$ and $\mathcal U_d$ → explicit clauses: every $q^d_\lambda$ (on unitaries) and every $p_\lambda$ is irreducible, and distinct $\lambda$ give inequivalent irreps on each side; reason: this is what "labels irreps" (p. 120) and the multiplicity-freeness of (5.14) assert.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Schur duality (unnumbered, §5.3, PDF 120), Eqs. (5.15)–(5.18), p. 120

import Mathlib
import Definitions.hex_c5.hex_88.Def_HarrowThesis_DualPairs_RepBasics
import Definitions.hex_ee.hex_6b.Def_HarrowThesis_DualPairs_SchurData

open scoped Matrix

namespace HarrowThesis.DualPairs

open QAlgorithms QAlgorithms.Schur

/-- **Schur duality** (Harrow, arXiv:quant-ph/0512255v1, §5.3, p. 120, Eqs. (5.15)–(5.16), (5.18)).
For all `d, n ≥ 0` there is a Schur basis: a unitary `U_Sch` from `(ℂ^d)^{⊗n}` onto
`⊕_{λ ∈ I_{d,n}} Q^d_λ ⊗ P_λ` with `U_Sch Q(U) P(s) U_Sch† = ⊕_λ q^d_λ(U) ⊗ p_λ(s)` for every
`U ∈ U_d` and `s ∈ S_n`; moreover each `q^d_λ` is an irrep of `U_d`, each `p_λ` is an irrep of `S_n`,
and distinct `λ ∈ I_{d,n}` give inequivalent irreps on both sides. -/
theorem schur_duality (d n : ℕ) :
    (∃ U : Matrix (SchurIdx d n) (Fin n → Fin d) ℂ, IsSchurTransform d n U) ∧
    (∀ la : Partition d n, IsIrreducibleFamily
      (fun W : Matrix.unitaryGroup (Fin d) ℂ => polynomialRepresentation la (W : Matrix _ _ ℂ))) ∧
    (∀ la : Partition d n, IsIrreducibleFamily
      (fun s : Equiv.Perm (Fin n) => spechtRepresentation la s)) ∧
    (∀ la mu : Partition d n, la ≠ mu → ¬ AreEquivalentFamilies
      (fun W : Matrix.unitaryGroup (Fin d) ℂ => polynomialRepresentation la (W : Matrix _ _ ℂ))
      (fun W : Matrix.unitaryGroup (Fin d) ℂ => polynomialRepresentation mu (W : Matrix _ _ ℂ))) ∧
    (∀ la mu : Partition d n, la ≠ mu → ¬ AreEquivalentFamilies
      (fun s : Equiv.Perm (Fin n) => spechtRepresentation la s)
      (fun s : Equiv.Perm (Fin n) => spechtRepresentation mu s)) := by sorry

end HarrowThesis.DualPairs
