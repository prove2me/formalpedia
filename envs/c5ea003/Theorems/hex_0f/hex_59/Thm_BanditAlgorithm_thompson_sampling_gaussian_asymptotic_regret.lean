-- Prove2me | Theorems.hex_0f.hex_59.Thm_BanditAlgorithm_thompson_sampling_gaussian_asymptotic_regret
-- name    : BanditAlgorithm.thompson_sampling_gaussian_asymptotic_regret
-- status  : Proved
-- author  : @Harry_Xu
-- created : 2026-07-30T19:52:47.881483+00:00
-- url     : https://prove2.me/theorems/0f59eb84-8c7a-4d9e-9c0a-9e73897725fb
-- title:
--   Gaussian Thompson Sampling has asymptotically optimal logarithmic regret
-- statement:
--   Consider Thompson sampling with the Gaussian update rule of Algorithm 24 on a $k$-armed unit-variance Gaussian bandit with mean vector $\mu$. Let $\Delta_i=\mu^*-\mu_i$ be the gap of arm $i$, and let $R_n$ denote expected cumulative regret. Then
--
--   $$
--   \lim_{n\to\infty}\frac{R_n}{\log n}
--   =
--   \sum_{i:\Delta_i>0}\frac{2}{\Delta_i}.
--   $$
--
--   Thus Gaussian Thompson sampling attains the Lai–Robbins instance-dependent asymptotic constant, with a genuine limit rather than only a limsup. The statement allows arbitrary real means because translating all Gaussian means does not change the gaps or the algorithm's regret.
--
--   **Formalization Note** The policy is characterized extensionally by `IsGaussianTSPolicy`, including the forced initial pulls induced by the point mass at positive infinity.
-- source:
--   Lattimore and Szepesvári, Bandit Algorithms (CUP 2020), Theorem 36.3, Eq. (36.6), printed p. 465; based on the pull-count decomposition in Theorem 36.2, printed p. 463.

import Definitions.hex_63.hex_af.Def_ThompsonSampling
import Definitions.hex_d7.hex_7c.Def_GaussianBandit
import Definitions.hex_6e.hex_dd.Def_banditRegret

open MeasureTheory ProbabilityTheory Filter

theorem BanditAlgorithm.thompson_sampling_gaussian_asymptotic_regret :
    ∀ (k : ℕ) [NeZero k] (μvec : Fin k → ℝ) (π : BanditPolicy k),
      IsGaussianTSPolicy π →
      Tendsto (fun n : ℕ ↦ banditRegret (gaussianBandit μvec) π n / Real.log n)
        atTop
        (nhds (∑ i ∈ Finset.univ.filter
            (fun i ↦ 0 < banditGap (gaussianBandit μvec) i),
          2 / banditGap (gaussianBandit μvec) i)) := by
  sorry
