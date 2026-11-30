-- Prove2me | Theorems.hex_fb.hex_b0.Thm_IncoherentPurity_Adaptive_stopped_ratio_martingale
-- name    : IncoherentPurity.Adaptive.stopped_ratio_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:29.921286+00:00
-- url     : https://prove2.me/theorems/fbb04818-480b-4f03-ada3-eef5c969a256
-- title:
--   Second-moment bound for a stopped multiplicative martingale
-- statement:
--   **Second-moment bound for a stopped multiplicative martingale.**
--
--   Let $(X,\mathcal F,\mu)$ be a probability space with a filtration $(\mathcal F_t)$. Let $\Phi_t$ be adapted processes with $\Phi_0=1$, and let $G_0\supseteq G_1\supseteq\cdots$ be adapted events. Assume that for every $t<N$, on $G_t$, the process evolves multiplicatively,
--   $$\Phi_{t+1}=\Phi_t(1+\xi_t),$$
--   where $\xi_t$ is $\mathcal F_{t+1}$-measurable and:
--
--   1. $|\xi_t|\le1$ on $G_t$;
--   2. $\mathbb E[\mathbf 1_{G_t}\xi_t\mid\mathcal F_t]=0$;
--   3. $\mathbb E[\mathbf 1_{G_t}\xi_t^2\mid\mathcal F_t]\le s$.
--
--   Then for every $r>0$,
--   $$\mu\bigl(G_N\cap\{|\Phi_N-1|>r\}\bigr)\le\frac{Ns(1+s)^N}{r^2}.$$
--
--   This abstracts Claim 6.10 of Chen–Huang–Li–Liu, which shows that the ratio of the Gaussian-averaged likelihood to its running approximation stays close to $1$ while the good events hold.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Claim 6.10 (pp.16-17), abstracted

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- CLHL22 Claim 6.10 (pp.16–17), abstracted: a process with `Φ₀ = 1` that, while the adapted
good events `G t` hold, evolves multiplicatively `Φ_{t+1} = Φ_t (1 + ξ_t)` with
`|ξ_t| ≤ 1`, `E[ξ_t | F_t] = 0` and `E[ξ_t² | F_t] ≤ s` on `G t`, satisfies
`P(G_N ∧ |Φ_N - 1| > r) ≤ N s (1+s)^N / r²` (stopped martingale + Chebyshev). -/
theorem stopped_ratio_martingale {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X) (hF : ∀ t, F t ≤ mX) (hmono : Monotone F)
    (N : ℕ) (Φ ξ : ℕ → X → ℝ) (G : ℕ → Set X) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r)
    (hΦ0 : ∀ x, Φ 0 x = 1)
    (hΦm : ∀ t, Measurable[F t] (Φ t)) (hξm : ∀ t, Measurable[F (t + 1)] (ξ t))
    (hGm : ∀ t, MeasurableSet[F t] (G t)) (hGanti : ∀ t, G (t + 1) ⊆ G t)
    (hstep : ∀ t, t < N → ∀ x ∈ G t, Φ (t + 1) x = Φ t x * (1 + ξ t x))
    (hbdd : ∀ t, t < N → ∀ x ∈ G t, |ξ t x| ≤ 1)
    (hmean : ∀ t, t < N → condExp (F t) μ ((G t).indicator (ξ t)) =ᵐ[μ] 0)
    (hvar : ∀ t, t < N → condExp (F t) μ ((G t).indicator (fun x => ξ t x ^ 2)) ≤ᵐ[μ] fun _ => s) :
  μ (G N ∩ {x | r < |Φ N x - 1|}) ≤
    ENNReal.ofReal ((N : ℝ) * s * (1 + s) ^ N / r ^ 2) := by
  sorry

end IncoherentPurity.Adaptive
