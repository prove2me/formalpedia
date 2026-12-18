-- Prove2me | Theorems.hex_fd.hex_ee.Thm_QSpeedupDepth_lemma_6_2
-- name    : QSpeedupDepth.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:45.648792+00:00
-- url     : https://prove2.me/theorems/fdee6d5e-a551-5d9d-9c9c-8052818775b7
-- title:
--   Lemma 6.2 (p. 19): good inputs are biased, Pr[Acc]·Pr[Rej ∩ Good] ≤ δ with γ* = c/(d⁴ t ln(1/δ))
-- statement:
--   There is an absolute $c>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm and $\delta\in(0,1)$, with $\gamma^*=c/(d^4t\ln(1/\delta))$ and $\mathrm{Good}=\{x:\ w_i^{(r)}(x)<\gamma^*\ \text{for all }r\in[d],i\in[N]\}$ (the complement of $\mathrm{Bad}=\{x:\exists r,i,\ w_i^{(r)}(x)\ge\gamma^*\}$),
--   $$\Pr[\mathrm{Acc}]\cdot\Pr[\mathrm{Rej}\cap\mathrm{Good}]\le\delta.$$
--
--   Differences from the source:
--   - reading: γ* := O(1/(d⁴ t ln(1/δ))) (§6.1, p. 19) → γ* = c/(d⁴ t ln(1/δ)) for an absolute c > 0 (∃ c); reason: the lemma lives in Section 6.1's context; the O-constant is the one chosen there
--   - encoding: δ (Lemma 6.1's target) → δ ∈ (0, 1); reason: γ* is undefined at δ = 1 (ln 1 = 0); for δ ≥ 1 the claim is trivial
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 6.2, p. 19

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 6.2** (good inputs are biased; arXiv:2608.19158v1, p. 19). With
`γ* = c/(d⁴ t ln(1/δ))` (§6.1) and `Good = {x : w_i^{(r)}(x) < γ* for all r, i}`,
`Pr[Acc] · Pr[Rej ∩ Good] ≤ δ`, for some absolute `c > 0` and all `δ ∈ (0, 1)`. -/
theorem lemma_6_2 : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (δ : ℝ), 0 < δ → δ < 1 →
      prSet A.AccSet * prSet (A.RejSet ∩ A.GoodStar (ParallelQueryAlg.gammaStar c d t δ)) ≤ δ := by sorry

end QSpeedupDepth
