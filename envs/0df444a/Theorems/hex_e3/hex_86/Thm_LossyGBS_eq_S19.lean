-- Prove2me | Theorems.hex_e3.hex_86.Thm_LossyGBS_eq_S19
-- name    : LossyGBS.eq_S19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:17.58447+00:00
-- url     : https://prove2.me/theorems/e3860574-e465-5d32-b318-cca28b355597
-- title:
--   Eq. (S19) — click count of the sampler: $\mathbb EL\le N\eta n_0$, $\Pr(L>k)\le E_0/k$, $\Pr(\text{click after }T)\le E_0e^{-T}$
-- statement:
--   Let $r>0$, $N\le M$, $V$ an isometry, $0\le\eta\le1$ and $E_0=N\eta n_0$. For the centered sampler started from $K_0$, with $L$ its total number of clicks:
--
--   1. the sampler terminates almost surely: its output law has total mass $1$;
--   2. $\mathbb EL\le E_0=N\eta n_0$;
--   3. $\Pr(L>k)\le E_0/k$ for every $k>0$;
--   4. $\Pr(\text{a click after fictitious time }T)\le E_0e^{-T}$.
--
--   The bound $\mathbb EL\le E_0$ is an upper bound, not an equality. Together with the closed-form steps, it gives the sampler polynomial expected cost.
--
--   Differences from the source:
--   - encoding: Q_G: stop with probability S_K(∞), else invert S_K(t) = ξ for ξ uniform on (S_K(∞), 1), flow, choose i ∝ λ_i, reset → samplerLaw: recursion on the number of clicks, next click at time t in output i with density S_K(t) λ_i(F_t K), then reset; output n after exactly |n| clicks; reason: −d/dt S_K(t) = S_K(t) ∑ᵢ λᵢ(F_t K) because ∑ᵢ Πᵢ = I, so the two descriptions give the same law of the counts
--   - reading: the process terminates almost surely; L the total number of clicks; a click after T in the sampler's cumulative fictitious time → samplerMass K₀ = 1; L = |n| of the output; lateClickProb = probability that the record is nonempty and its last click occurs after T; reason: every click adds one count, and some click is after T iff the last one is
--   - reading: Pr(L > k) ≤ E₀/k (k unspecified) → for every real k > 0; reason: the Markov-type bound is stated for any positive threshold
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S19), SM p. 4 (PDF 10)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S19)** (termination and click count; arXiv:2610.06526v1, SM p. 4, PDF 10).  Let `r > 0`,
`N ≤ M`, `V` an isometry, `0 ≤ η ≤ 1`, `E₀ = N η n₀`.  The sampler started from `K₀` terminates
almost surely (its output law has total mass one), and its total number `L` of clicks obeys
`E L ≤ E₀`, `Pr(L > k) ≤ E₀/k` for every `k > 0`, and `Pr(a click after T) ≤ E₀ e^{−T}`. -/
theorem eq_S19 (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    samplerMass (initialCov r η V) = 1 ∧
    expectedClicks (initialCov r η V) ≤ ENNReal.ofReal (N * η * n0 r) ∧
    (∀ k : ℝ, 0 < k →
      clicksExceedProb (initialCov r η V) k ≤ ENNReal.ofReal (N * η * n0 r / k)) ∧
    ∀ T : ℝ, lateClickProb (initialCov r η V) T ≤ ENNReal.ofReal (N * η * n0 r * Real.exp (-T)) := by sorry

end LossyGBS
