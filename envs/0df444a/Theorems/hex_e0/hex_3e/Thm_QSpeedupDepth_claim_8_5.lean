-- Prove2me | Theorems.hex_e0.hex_3e.Thm_QSpeedupDepth_claim_8_5
-- name    : QSpeedupDepth.claim_8_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:14.151826+00:00
-- url     : https://prove2.me/theorems/e03e5c0f-d0d6-5281-bd92-5a309a18248c
-- title:
--   Claim 8.5 (p. 33): removing the dependence on N
-- statement:
--   There is an absolute $C>0$ such that for every function $\eta(t,d,\varepsilon,\delta,N)$: if for all $N$, $t,d\ge1$, $\varepsilon,\delta>0$ every $\eta(t,d,\varepsilon,\delta,N)$-regular $t$-parallel $d$-round algorithm on $N$ bits has $\Pr[|f-\mathbb Ef|\ge\varepsilon]\le\delta$, then every $t$-parallel $d$-round algorithm that is $\eta'$-regular with $\eta'\le\eta(t,d,\varepsilon,\delta,\lceil2^{Ctd}/(\varepsilon^4\delta^2)\rceil)$ has $\Pr[|f-\mathbb Ef|\ge2\varepsilon]\le2\delta$.
--
--   Differences from the source:
--   - reading: 2^{O(td)} → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: 2^{O(td)}/ε⁴δ² as the argument N → ⌈2^{C t d}/(ε⁴ δ²)⌉ (a natural number); reason: N is a number of variables
--   - encoding: ε, δ (implicitly positive), t, d → ε, δ > 0 and t, d ≥ 1 in the hypothesis and the conclusion; reason: 1/(ε⁴δ²) is undefined otherwise; at t = 0 or δ ≤ 0 degenerate algorithms would make the hypothesis unsatisfiable
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Claim 8.5, p. 33

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Claim 8.5** (removing dependence on `N`; arXiv:2608.19158v1, p. 33). If every `η(t,d,ε,δ,N)`-regular
`t`-parallel `d`-round algorithm (on `N` variables) satisfies `Pr[|f − E f| ≥ ε] ≤ δ`, then every
such algorithm that is `η`-regular with `η ≤ η(t, d, ε, δ, ⌈2^{C t d}/(ε⁴ δ²)⌉)` satisfies
`Pr[|f − E f| ≥ 2ε] ≤ 2δ` (`C` absolute). -/
theorem claim_8_5 : ∃ C : ℝ, 0 < C ∧ ∀ η : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ,
    (∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ A : ParallelQueryAlg N t d,
      A.IsRegular (η t d ε δ N) → A.devProb ε ≤ δ) →
    ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ (A : ParallelQueryAlg N t d) (η' : ℝ),
      A.IsRegular η' → η' ≤ η t d ε δ ⌈(2 : ℝ) ^ (C * t * d) / (ε ^ 4 * δ ^ 2)⌉₊ →
      A.devProb (2 * ε) ≤ 2 * δ := by sorry

end QSpeedupDepth
