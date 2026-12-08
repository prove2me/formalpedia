-- Prove2me | Theorems.hex_fe.hex_b4.Thm_RenyiNonaddAllP_lemma_II_3
-- name    : RenyiNonaddAllP.lemma_II_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:17.841481+00:00
-- url     : https://prove2.me/theorems/feb456be-a0c8-5105-9c21-e85c44994404
-- title:
--   Lemma II.3 (random compression formula): a.s., for all $a$, $\lambda_{\max}(\sum_ia_iP^{(n)}_{ii})\to\max_{\mathcal D_{k,t}}\sum_ia_iu_i$
-- statement:
--   Let $P_n$ be a Haar-random projection of rank $d_n$ on $\mathbb C^n\otimes\mathbb C^k$ with $1\le d_n\le nk$ and $d_n/(kn)\to t\in(0,1)$ (no independence assumed), and write $P_n=\sum_{i,j}P^{(n)}_{ij}\otimes|i\rangle\langle j|$ with $P^{(n)}_{ij}\in M_n$. On an event of probability one, simultaneously for every $a\in\mathbb R^k$,
--   $$\lim_{n\to\infty}\lambda_{\max}\Big(\sum_{i=1}^ka_iP^{(n)}_{ii}\Big)=\max_{u\in\mathcal D_{k,t}}\sum_ia_iu_i.\qquad(17)$$
--
--   Differences from the source:
--   - encoding: P_n a Haar-random projection of rank d_n on C^n ⊗ C^k, d_n/(kn) → t (no joint law printed) → HaarProjSeq Ω μ k t (measurable P_n with the Haar-projection law, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t), arbitrary joint law, quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: max_{u∈D_{k,t}} → sSup of the image; reason: attained maximum equals the supremum
--   - reading: "Let n, k, d ∈ N with 1 ≤ d ≤ nk … rank d_n" → 1 ≤ d_n ≤ nk for every n ≥ 1 and k ≥ 1; reason: the printed d is the sequence d_n
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma II.3, p. 6 (PDF 6)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma II.3** (Random compression formula; arXiv:2607.15210v2, p. 6). Let `P_n` be Haar-random
projections of ranks `d_n` on `ℂⁿ ⊗ ℂᵏ` with `d_n/(kn) → t ∈ (0,1)` (no joint law imposed), and
`P_n = Σ_{i,j} P^{(n)}_{ij} ⊗ |i⟩⟨j|`. On one event of probability one, simultaneously for every
`a ∈ ℝᵏ`, `λ_max(Σ_i a_i P^{(n)}_{ii}) → max_{u ∈ D_{k,t}} Σ_i a_i u_i` (17). -/
theorem lemma_II_3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (M : HaarProjSeq Ω μ k t) :
    ∀ᵐ ω ∂μ, ∀ a : Fin k → ℝ,
      Tendsto (fun n => lamMax (∑ i, ((a i : ℝ) : ℂ) • block (M.P n ω) i i)) atTop
        (𝓝 (sSup ((fun u : Fin k → ℝ => ∑ i, a i * u i) '' Dkt k t))) := by sorry

end RenyiNonaddAllP
