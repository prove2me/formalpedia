-- Prove2me | Theorems.hex_ff.hex_9a.Thm_ObfArbQC_lemma_4_9
-- name    : ObfArbQC.lemma_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:15.356491+00:00
-- url     : https://prove2.me/theorems/ff9a6989-c6a6-5fea-b6c8-097be6eea2d0
-- title:
--   Lemma 4.9: existence and uniqueness of the invariant measure $\mu^{\mathsf{unif}}_\Phi$ on $\mathcal U(2^m)|_\Phi$
-- statement:
--   Let $\Phi:\mathcal D_n\to\mathcal D_{n'}$ be a quantum map and $m\ge n+2n'$. There exists a unique probability measure $\mu$ on the Borel subsets of $\mathcal U(2^m)|_\Phi$ (with the subspace topology) such that for every Borel $A\subseteq\mathcal U(2^m)|_\Phi$, every $U\in\mathcal U(2^{m-n'})$ and every $U'\in\mathcal U(\mathrm{span}\{|x\rangle\}_{x\in[2^m-2^n]})$,
--   $$\mu\big((U\otimes I_{n'})A\big)=\mu(AU')=\mu(A).$$
--   Moreover its pushforward to $\mathcal U(2^m)$ under the inclusion is $\mu^{\mathsf{unif}}_\Phi(2^m)$, the law of $(U\otimes I_{n'})VU'$ for Haar-random $U,U'$ and any fixed extension $V$.
--
--   $\mu^{\mathsf{unif}}_\Phi$ depends only on $m$ and $\Phi$, which is what makes the ideal functionality of Figure 1 a function of $(\lambda,p,\Phi)$ alone.
--
--   Differences from the source:
--   - encoding: width m with m ≥ n + 2n' → width r + n' with n + n' ≤ r; reason: the same set of widths
--   - generalization: the unique invariant measure, denoted μ^unif_Φ and identified with its pushforward to U(2^m) → the unique invariant measure exists, and its pushforward equals the mission's μ^unif_Φ (the law of (U⊗I)VU' for a fixed V); reason: the extra clause ties the mission's sampling definition to the paper's definition; dropping it gives the paper's statement
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Lemma 4.9, pp. 30-32 (PDF 30-32)

import Mathlib
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Lemma 4.9** (arXiv:2601.08969v2, p. 30): for a quantum map `Φ : D_n → D_{n'}` and
`m = r + n' ≥ n + 2n'`, there is a unique probability measure on the Borel sets of `U(2^m)|_Φ` with
`μ((U ⊗ I_{n'})A) = μ(A U') = μ(A)` for all Borel `A`, `U ∈ U(2^{m−n'})`,
`U' ∈ U(span{|x⟩}_{x∈[2^m−2^n]})`; its pushforward to `U(2^m)` is `μ^unif_Φ(2^m)`. -/
theorem lemma_4_9 (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) :
    (∃! μ : Measure (extSet r n n' Φ), IsUnifExt μ) ∧
    ∀ μ : Measure (extSet r n n' Φ), IsUnifExt μ → μ.map Subtype.val = muUnif r n n' Φ := by sorry

end ObfArbQC
