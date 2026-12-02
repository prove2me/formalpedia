-- Prove2me | Theorems.hex_dd.hex_ef.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_arrival_fclt
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_ii_arrival_fclt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:35:14.445948+00:00
-- url     : https://prove2.me/theorems/ddef2dbb-fe97-55ea-8ba7-b70bc4f42cda
-- title:
--   Lemma 4.4(ii): FCLT for the arrival streams $\hat E^n_i$
-- statement:
--   This is the arrival-stream half of Lemma 4.4(ii) of Atar–Ichiba, written for one server. It is stated as a functional central limit theorem: the finite-dimensional distributions converge, and the paths satisfy an asymptotic equicontinuity (modulus) bound.
--
--   Fix a server $i\in[N]$. For the $n$-th system, $E^n_i$ is a Poisson process with rate $\lambda^n_i$. Its diffusion-scaled centered version is
--
--   $$
--   \hat E^n_i(t)=n^{-1/2}\big(E^n_i(t)-\lambda^n_i t\big),\qquad t\ge0 .
--   $$
--
--   Assume the scaling condition (2.9), $n^{-1/2}(\lambda^n_i-n\lambda_i)\to\hat\lambda_i$ with $\lambda_i>0$. In particular $n^{-1}\lambda^n_i\to\lambda_i$. Let $B$ be a standard one-dimensional Brownian motion with continuous paths, on any probability space. Then:
--
--   1. **Finite-dimensional convergence.** For all times $0\le\tau_1,\dots,\tau_q$,
--   $$
--   \big(\hat E^n_i(\tau_1),\dots,\hat E^n_i(\tau_q)\big)\ \Longrightarrow\ \big(\lambda_i^{1/2}B(\tau_1),\dots,\lambda_i^{1/2}B(\tau_q)\big)\qquad(n\to\infty).
--   $$
--   2. **Modulus bound.** For every $T\in\mathbb N$ and $\varepsilon,\eta>0$ there is $\delta>0$ such that, for all large $n$,
--   $$
--   \mathbb P\Big(\exists\, s,t\in[0,T],\ |s-t|\le\delta,\ |\hat E^n_i(s)-\hat E^n_i(t)|\ge\varepsilon\Big)\le\eta .
--   $$
--
--   Together these two properties give $\hat E^n_i\Rightarrow\lambda_i^{1/2}B$ in the Skorokhod space, the Poisson case of the central limit theorem for renewal processes (Billingsley, §17). In the paper this is the first assertion of the proof of Lemma 4.4(ii). Combined with the service streams and independence, it yields $(\hat E^n,\hat S^n)\Rightarrow(E,S)$.
--
--   **Formalization Note.** The probability in the modulus bound is the outer measure of the event, so no measurability of the event is asserted. Times are real numbers $\tau_j\ge0$. The Brownian motion is indexed by $\mathbb R_{\ge0}$ via `toNNReal`.
-- source:
--   Atar–Ichiba 2024, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load-Balancing Model, https://arxiv.org/abs/2409.15121v1, Lemma 4.4(ii) and its proof (first assertion: Ê^n ⇒ E via the CLT for renewal processes [Billingsley §17] and n^{-1}λ^n_i → λ_i from (2.9))

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open Set

namespace RankBasedSDI.LoadBalancing

theorem lemma_4_4_ii_arrival_fclt {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω) :
    haveI := S.isProbability
    (∀ (q : ℕ) (τ : Fin q → ℝ), (∀ j, 0 ≤ τ j) →
      TendstoInDistribution (fun (n : ℕ) ω j => Ehat S n ω (τ j) i) atTop
        (fun ω j => Real.sqrt (H.lam i) * B (τ j).toNNReal ω) (fun _ => S.P) P') ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Ehat S n ω s i - Ehat S n ω t i|} ≤ ENNReal.ofReal η) := by sorry

end RankBasedSDI.LoadBalancing
