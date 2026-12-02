-- Prove2me | Theorems.hex_ff.hex_b2.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_limit_filtration
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_limit_filtration
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:07:52.781933+00:00
-- url     : https://prove2.me/theorems/ffb293a4-fbd1-599d-852d-dd1db723a4e1
-- title:
--   Prop 4.1(ii): a usual filtration making the limit B Brownian and X, L, P adapted
-- statement:
--   **A filtration for the limit of Proposition 4.1(ii).**
--
--   Assume heavy traffic and $(\mathrm{IC}_0)$. Let $\varphi$ be a strictly increasing sequence. Suppose $(X,L,E,S,P)$ is a process on a probability space $(\Omega',\mathcal F',P')$ such that
--
--   1. each $X(t),L(t),E(t),S(t),P(t)$, $t\ge0$, is measurable;
--   2. every path is continuous on $[0,\infty)$;
--   3. $(X,L,E,S,P)$ is a coupling limit of $(\hat X^{\varphi(k)},\hat L^{\varphi(k)},\hat E^{\varphi(k)},\hat S^{\varphi(k)},\hat P^{\#,\varphi(k)})$.
--
--   Then there is a filtration $(\mathcal F_t)_{t\ge0}$ satisfying the usual conditions such that
--
--   $$
--   B_i=\sigma_i^{-1}(E_i-S_i),\qquad \sigma_i=\big(\lambda_i+\mu_i(\sigma_i^{\mathrm{ser}})^2\big)^{1/2},
--   $$
--
--   is an $N$-dimensional standard $(\mathcal F_t)$-Brownian motion, and $X$, $L$ and $P$ are $(\mathcal F_t)$-adapted.
--
--   This is the stochastic-basis part of the statement that $(X,L,B)$ is a weak solution of (SDIR) in Proposition 4.1(ii) of Atar–Ichiba. The limits $E$ and $S$ of $\hat E^n$ and $\hat S^n$ are independent Brownian motions with variances $\lambda_i$ and $\mu_i(\sigma^{\mathrm{ser}}_i)^2$ (Lemma 4.4(ii)). The increments of $B$ after time $t$ are independent of the joint history of $(X,L,P,B)$ up to $t$; the paper uses this implicitly.
--
--   **Formalization Note** The usual conditions are the mission's `UsualConditions` (right-continuity and completeness). An $\mathbb F$-Brownian motion is the mission's `IsFBrownian`.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii) (statement: (X,L,B) forms a weak solution to (SDIR)); Lemma 4.4(ii)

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
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem proposition_4_1_ii_limit_filtration {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Ω' : Type) [mΩ' : MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X L E Sl Pl : Ω' → ℝ → Fin N → ℝ)
    (hmeas : ∀ t : ℝ≥0, Measurable (fun ω => X ω t) ∧ Measurable (fun ω => L ω t) ∧
      Measurable (fun ω => E ω t) ∧ Measurable (fun ω => Sl ω t) ∧ Measurable (fun ω => Pl ω t))
    (hcont : ∀ ω (i : Fin N), ContinuousOn (fun t => X ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => L ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => E ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => Sl ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => Pl ω t i) (Set.Ici 0))
    (hlim : CouplingConverges S.P P'
      (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (Xhat S (φ k) ω t) (Lhat S (φ k) ω t)) (Ehat S (φ k) ω t)) (Shat S (φ k) ω t))
        (PhatSharp H (φ k) ω t))
      (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t))) :
    ∃ F : Filtration ℝ≥0 mΩ', UsualConditions P' F ∧
      IsFBrownian P' F (fun ω t i => (E ω t i - Sl ω t i) / diffSigma H i) ∧
      (∀ t : ℝ≥0, Measurable[F t] (fun ω => X ω t)) ∧
      (∀ t : ℝ≥0, Measurable[F t] (fun ω => L ω t)) ∧
      (∀ t : ℝ≥0, Measurable[F t] (fun ω => Pl ω t)) := by sorry

end RankBasedSDI.LoadBalancing
