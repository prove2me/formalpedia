-- Prove2me | Theorems.hex_fb.hex_eb.Thm_QSpeedupDepth_proposition_10_6
-- name    : QSpeedupDepth.proposition_10_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:56.85221+00:00
-- url     : https://prove2.me/theorems/fbebe5fe-4a2d-55db-ab79-04a419ecb100
-- title:
--   Proposition 10.6 (p. 40): heavy hitters via binary search with an interval estimation oracle (corrected: time also polynomial in 1/τ)
-- statement:
--   There are absolute $c,C>0$ such that for all $N$, $M\ge0$, $\tau,\delta>0$ there is an adaptive algorithm with access to an estimation oracle such that: for every cost function $T(\varepsilon,\gamma)\ge0$, every run costs at most $C\big(1+M+1/\tau+\ln N+T(\tau/4,\ c\delta\tau/((1+M)(1+\ln N)))\big)^C$ (a call $\mathrm{Est}(S,\varepsilon,\gamma)$ costs $T(\varepsilon,\gamma)+1$); and for all weights $W_j\in[0,1]$ with $\sum_jW_j\le M$ and every oracle $\mathrm{Est}$ with $\Pr[|\hat W(S)-W(S)|\ge\varepsilon]\le\gamma$ on every interval $S=[a,b]$: (i) if some $W_{i^\star}\ge\tau$, it returns some $i$ with $W_i\ge\tau/2$ with probability $\ge1-\delta$; (ii) if no $W_{i^\star}\ge\tau/2$, it returns $\bot$ with probability $\ge1-\delta$.
--
--   Differences from the source:
--   - correction: time poly(M, log N, T(τ/4, Ω(δτ/(M log N)))) → cost ≤ C(1 + M + 1/τ + ln N + T(τ/4, cδτ/((1+M)(1+ln N))))^C; reason: the proof (p. 51) makes O((M/τ) log N) calls; with an exact Est (T constant), W_j = 1/N, M = 1, τ = 1/N every interval survives every level, so ≥ N calls are needed, which is not poly(M, log N, T); Corollary 10.7, the only use, has 1/τ
--   - correction: Ω(δτ/(M log N)), log N → c·δτ/((1 + M)(1 + ln N)), 1 + ln N; reason: M log N = 0 for N = 1 or M = 0 makes the printed failure probability undefined
--   - encoding: an algorithm running in time … with access to Est → EstAlg: an adaptive strategy calling Est on intervals (each call fresh), cost = Σ (T(ε, γ) + 1) over the calls + 1; T ≥ 0; reason: the paper fixes no machine model; its time is dominated by the Est calls
--   - encoding: M (a bound on Σ W_j) → 0 ≤ M; reason: a bound on a sum of nonnegative weights
-- source:
--   arXiv:2608.19158v1, Proposition 10.6, p. 40

import Mathlib
import Definitions.hex_2d.hex_d5.Def_QSpeedupDepth_HeavyHitters

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Proposition 10.6** (heavy hitters via binary search; arXiv:2608.19158v1, p. 40). For weights
`W_j ∈ [0, 1]` with `Σ_j W_j ≤ M` and an estimation oracle `Est` on intervals, for any `τ, δ > 0`
there is an algorithm of cost `poly(M, 1/τ, log N, T(τ/4, Ω(δτ/(M log N))))` that (i) returns some
`i` with `W_i ≥ τ/2` w.p. `≥ 1 − δ` if some `W_{i*} ≥ τ`; (ii) returns `⊥` w.p. `≥ 1 − δ` if no
`W_{i*} ≥ τ/2`. -/
theorem proposition_10_6 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (M τ δ : ℝ), 0 ≤ M → 0 < τ → 0 < δ →
    ∃ Alg : EstAlg (Option (Fin N)),
      (∀ T : ℝ → ℝ → ℝ, (∀ ε γ, 0 ≤ T ε γ) →
        Alg.CostLE T (C * (1 + M + 1 / τ + Real.log N +
          T (τ / 4) (c * δ * τ / ((1 + M) * (1 + Real.log N)))) ^ C)) ∧
      ∀ W : Fin N → ℝ, (∀ j, 0 ≤ W j ∧ W j ≤ 1) → ∑ j, W j ≤ M → ∀ Est : EstOracle, IsEstOracle W Est →
        ((∃ i, τ ≤ W i) →
          1 - δ ≤ ((Alg.run Est).toOuterMeasure {o | ∃ i, o = some i ∧ τ / 2 ≤ W i}).toReal) ∧
        ((∀ i, W i < τ / 2) → 1 - δ ≤ ((Alg.run Est) none).toReal) := by sorry

end QSpeedupDepth
