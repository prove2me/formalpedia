-- Prove2me | Theorems.hex_f9.hex_11.Thm_LightTailBandit_eq_21
-- name    : LightTailBandit.eq_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-31T09:25:51.130996+00:00
-- url     : https://prove2.me/theorems/f9119267-edd2-4669-981e-73f6e782965b
-- title:
--   (21), App. p.22 — SE, $k\in\mathcal A_0$, arm $b$ eliminated first: probability at most $KT\exp(-(x-2K)_+\sqrt{\eta_1\ln T}/(16\sigma\sqrt{KT}))$
-- statement:
--   Throughout, $K\ge2$ arms and a horizon $T$ with $T\ge3$ and $T\ge K$ are fixed, $\sigma>0$, rounds are $t=1,\dots,T$, and the reward of round $t$ is $r_{t,a_t}=\theta_{a_t}+\epsilon_{t,a_t}$, where the noise $\epsilon_{t,k}$ of round $t$ and arm $k$ is independent of everything observed before round $t$ and is $\sigma$-sub-Gaussian: $\mathbb E[e^{\lambda\epsilon_{t,k}}]\le e^{\lambda^2\sigma^2/2}$ for all real $\lambda$. The action $a_t$ may depend only on the past (and on independent internal randomization). $n_k$ is the number of pulls of arm $k$ in the $T$ rounds, $\theta_*=\max_k\theta_k$, $\Delta_k=\theta_*-\theta_k\le1$, and the bonus is $\mathrm{rad}(n)=\sigma\sqrt{\ln T/n}\,\max\{\sqrt{\eta_1T/(nK)},\sqrt{\eta_2}\}$ (6).
--
--   Let $\eta_1>0$, $\eta_2\ge0$, $x\ge2K$, let $b$ be an optimal arm and $k\ne b$. For successive elimination with the bonus (6),
--   $$
--   P\Big((n_k-1)\Delta_k\ge\tfrac{x-2K}{4K},\ k\in\mathcal A_0,\ \bar S_k\Big)\le KT\,\exp\left(-\frac{(x-2K)_+\sqrt{\eta_1\ln T}}{16\sigma\sqrt{KT}}\right).
--   $$
--
--   This is the second of the four terms of the SE decomposition; it contributes the third exponential of Theorem 5.
--
--   **Formalization Note** $n_k-1$ is real subtraction and $(\cdot)_+=\max(\cdot,0)$, applied before squaring. The run predicate holds on every sample path.
--
--   Differences from the source:
--   - reading: ϵ_{t,k} is σ-subGaussian, glossed on p.8 as max{P(ϵ_{t,k} ≥ x), P(ϵ_{t,k} ≤ −x)} ≤ exp(−x²/(2σ²)) → E[exp(λ ε t k)] ≤ exp(λ²σ²/2) for every real λ (HasSubgaussianMGF with parameter σ²); reason: Lemma 1 and every 'concentration of subGaussian variables' step of the proof need the moment-generating-function bound, which the tail display does not imply (Lemma 1 fails under the display alone: two-point noise ±σ√(2 ln 2), T = 36, P(N ≥ 18a) = 135142796/2³⁶ > 2⁻⁹); the MGF condition is the standard meaning of σ-subGaussian and covers the Gaussian and bounded noises named on p.9
--   - generalization: noise ϵ_{t,k} sampled independently, zero mean, for each round and arm; the policy maps the history H_t (and its own randomization) to a_t → a noise table ε t k and a filtration ℱ with ε t k ℱ(t+1)-measurable and independent of ℱ t, and a t ℱ t-measurable; no independence across arms within a round is assumed; reason: the paper's model is the special case ℱ t = σ(noises of rounds before t, the policy's internal randomness up to t); only the independence of each round's noise from the past is used
--   - generalization: Algorithm 1 pulls each arm of A once per phase, in an unspecified order → IsSERun: any order inside a phase, deterministic or randomized, on every sample path; reason: every run of Algorithm 1 satisfies the predicate; the order inside a phase does not enter the regret bound
--   - reading: Algorithm 1, line 3: pull each arm in A once, even if this overruns T → the run stops at round T; a last phase may be cut short and does no elimination; reason: the regret counts exactly T rounds
--   - reading: line 4: eliminate k if ∃k′: θ̂_{t_{k′}(n),k′} − rad(n_{t,k′}) > θ̂_{t_k(n),k} + rad(n_{t,k}) → k′ ranges over the current active set, all eliminations of a phase use the same estimates, and both radii are rad(n) since every active arm has n pulls; reason: an eliminated arm has no n-th sample, so θ̂_{t_{k′}(n),k′} is defined only for active k′; the pull-count invariant is proved in the verification file
--   - generalization: arm 1 is the optimal arm (WLOG), k ≠ 1 → b is any arm with θ b = θ_*, k ≠ b; reason: with several optimal arms every choice of b is covered; it specializes to the paper's arm 1
--   - encoding: Let x ≥ 2K (part 2 of the proof) → 2K ≤ x as a hypothesis; reason: as printed
--   - encoding: rounds t = 1, …, T and arms [K] → rounds 0, …, T − 1 (Lean round t is the paper's round t + 1) and Fin K; reason: Lean convention; same instances
--   - encoding: S_k = {Arm 1 is not eliminated before arm k} → bSurvives: in every phase starting no later than round T in which b is inactive, k is inactive; reason: phases after T are not part of the run
--   - reading: P(n_k∆_k ≥ (x − 2K)/4K, S̄_k, k ∈ A₀) in (21) → the event with (n_k − 1)Δ_k ≥ (x − 2K)/(4K); reason: the decomposition on p.20 produces (n_k − 1)Δ_k, and the derivation reaches Δ_k ≥ (x − 2K)/(4T) only through n_k − 1 ≤ T/K; with n_k the term would not match the decomposition
-- source:
--   Simchi-Levi, Zheng, Zhu, A Simple and Optimal Policy Design with Safety against Heavy-Tailed Risk for Stochastic Bandits, arXiv:2206.02969v6, Online Appendix, proof of Theorem 5, part 2(a), pp.21–22 (PDF pp.58–59), eq. (21)

import Mathlib
import Definitions.hex_19.hex_c3.Def_FoundationsRL_Bandits_pullCount
import Definitions.hex_97.hex_77.Def_LightTailBandit_IsNoiseModel
import Definitions.hex_51.hex_e3.Def_LightTailBandit_reward
import Definitions.hex_f2.hex_2c.Def_LightTailBandit_pseudoRegret
import Definitions.hex_56.hex_01.Def_LightTailBandit_rad
import Definitions.hex_ac.hex_77.Def_LightTailBandit_IsUCBRun
import Definitions.hex_94.hex_1d.Def_LightTailBandit_IsSERun
import Definitions.hex_56.hex_6f.Def_LightTailBandit_goodEvent

open MeasureTheory ProbabilityTheory FoundationsRL.Bandits

namespace LightTailBandit

/-- **(21): SE, `k ∈ A₀`, arm `b` eliminated first** (Simchi-Levi, Zheng, Zhu, *A Simple and Optimal Policy Design with Safety against Heavy-Tailed Risk
for Stochastic Bandits*, arXiv:2206.02969v6, Online Appendix, proof of Theorem 5, part 2(a), pp.21–22 (PDF pp.58–59), eq. (21)).

For successive elimination with the bonus (6), `η₁ > 0`, `η₂ ≥ 0`, `x ≥ 2K` and an arm `k ≠ b`:
`P((n_k − 1)Δ_k ≥ (x−2K)/(4K), k ∈ A₀, S̄_k) ≤ K T exp(−(x − 2K)₊ √(η₁ ln T) / (16σ√(KT)))`.

**Formalization Note.** Rounds are 0-based (Lean round `t < T` is the paper's round `t + 1`), arms are `Fin K`, the
noise is a table `ε t k` with a filtration `ℱ` (`IsNoiseModel`), and σ-subGaussian is read as the
moment-generating-function condition with variance proxy `σ²`. `b` is any optimal arm (the paper's
"arm 1"), `n_k = pullCount (a · ω) T k`, and `n_k − 1` is real subtraction. The event carries `n_k − 1` as in the decomposition of p.20 (the page prints `n_kΔ_k` in (21)). -/
theorem eq_21 {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    {σ η₁ η₂ : ℝ} (hσ : 0 < σ) (hη₁ : 0 < η₁) (hη₂ : 0 ≤ η₂)
    (θ : Fin K → ℝ) (hgap : ∀ k, gap θ k ≤ 1)
    (ε : ℕ → Fin K → Ω → ℝ) (a : ℕ → Ω → Fin K)
    (hε : IsNoiseModel μ ℱ T σ ε) (ha : IsAdaptedActions ℱ T a)
    (hrun : ∀ ω, IsSERun σ η₁ η₂ T θ (ε · · ω) (a · ω))
    (x : ℝ) (hx : 2 * K ≤ x) (b k : Fin K) (hb : θ b = θstar θ) (hkb : k ≠ b) :
    μ.real {ω | (x - 2 * K) / (4 * K) ≤ ((pullCount (a · ω) T k : ℝ) - 1) * gap θ k ∧
        inA0 T (a · ω) b k ∧
        ¬ bSurvives σ η₁ η₂ T θ (ε · · ω) (a · ω) b k} ≤
      (K : ℝ) * T * Real.exp (-(max (x - 2 * K) 0 * Real.sqrt (η₁ * Real.log T)) /
        (16 * σ * Real.sqrt ((K : ℝ) * T))) := by sorry

end LightTailBandit
