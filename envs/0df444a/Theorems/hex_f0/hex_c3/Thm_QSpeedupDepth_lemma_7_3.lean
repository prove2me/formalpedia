-- Prove2me | Theorems.hex_f0.hex_c3.Thm_QSpeedupDepth_lemma_7_3
-- name    : QSpeedupDepth.lemma_7_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:11.304873+00:00
-- url     : https://prove2.me/theorems/f0c3b62b-9615-5d6c-ae8d-27b5f1e74115
-- title:
--   Lemma 7.3 (p. 24): regularity implies few bad inputs, Pr[Bad(r) ∩ Good(≤r−1)] ≤ (N choose m_r)·exp(−Ω(γ_r m_{r−1}/(t r³)))
-- statement:
--   There are absolute $C,c>0$ such that for every $t$-parallel $d$-round algorithm, parameters $m_1\ge\dots\ge m_d$ in $[N]$ and reals $\gamma_1,\dots,\gamma_d$, every $r\in\{2,\dots,d\}$ and $\eta$: if $A$ is $\eta$-regular, $\eta\le\gamma_r/(4m_r)$ and $\gamma_r\ge C\sum_{r'<r}\gamma_{r'}(r-r')^2$, then
--   $$\Pr\big[\mathrm{Bad}(r)\cap\mathrm{Good}(\le r-1)\big]\le\binom{N}{m_r}\exp\Big(-\frac{c\,\gamma_r m_{r-1}}{t r^3}\Big),$$
--   with $\mathrm{Bad}(r)=\{x: D_x^{(r)}\text{ is }(m_r,\gamma_r)\text{-hit}\}$ and $\mathrm{Good}(\le r)$ the complement of $\bigcup_{r'\le r}\mathrm{Bad}(r')$ (Eq. (15)).
--
--   Differences from the source:
--   - reading: γ_r ≥ Ω(Σ_{r′<r} γ_{r′}(r − r′)²) and exp(−Ω(·)) → γ_r ≥ C·Σ … and exp(−c·…), with C, c absolute and quantified together; reason: p. 28: 'Using an appropriately large choice of constant in our assumption'
--   - generalization: γ_1 ≤ ⋯ ≤ γ_d with γ_r ∈ [0, 1] (Section 7's parameters, Definition 7.1) → arbitrary real γ; reason: the proof does not use the monotonicity of γ; for γ_r ∉ [0,1] hit/spread are trivial; the source's parameters are a special case
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 7.3, p. 24

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 7.3** (regularity ⇒ few bad inputs; arXiv:2608.19158v1, p. 24). For antitone
`m_1 ≥ ⋯ ≥ m_d` in `[N]`, `r ∈ {2, …, d}`, if `η ≤ γ_r/(4 m_r)` and
`γ_r ≥ C Σ_{r' < r} γ_{r'} (r − r')²`, then
`Pr[Bad(r) ∩ Good(≤ r−1)] ≤ (N choose m_r) · exp(−c γ_r m_{r−1}/(t r³))` (`C, c` absolute). -/
theorem lemma_7_3 : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d)
    (m : ℕ → ℕ) (γ : ℕ → ℝ), (∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N) →
    (∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁) →
    ∀ r : ℕ, 2 ≤ r → r ≤ d → ∀ η : ℝ, A.IsRegular η → η ≤ γ r / (4 * m r) →
      C * ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 ≤ γ r →
      prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
        (N.choose (m r) : ℝ) * Real.exp (-(c * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by sorry

end QSpeedupDepth
