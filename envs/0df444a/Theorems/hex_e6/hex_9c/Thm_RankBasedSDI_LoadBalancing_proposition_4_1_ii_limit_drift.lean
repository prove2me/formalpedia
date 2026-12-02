-- Prove2me | Theorems.hex_e6.hex_9c.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_limit_drift
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_limit_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:07:52.046972+00:00
-- url     : https://prove2.me/theorems/e69c960c-2ebd-5b3c-913f-22f4bf2502b1
-- title:
--   Prop 4.1(ii): right derivatives of the limit drift lie in the rank-based convex hull
-- statement:
--   **The drift inclusion for the limit in Proposition 4.1(ii).**
--
--   Assume heavy traffic and $(\mathrm{IC}_0)$. Let $\varphi$ be a strictly increasing sequence. Suppose $(X,L,E,S,P)$ is a process on $(\Omega',\mathcal F',P')$ with almost surely continuous paths on $[0,\infty)$, and suppose it is a coupling limit of $(\hat X^{\varphi(k)},\hat L^{\varphi(k)},\hat E^{\varphi(k)},\hat S^{\varphi(k)},\hat P^{\#,\varphi(k)})$.
--
--   Then almost surely the following holds for every $s\ge0$. If $v\in\mathbb R^N$ is the right derivative of $P$ at $s$, that is, $\frac{d^+}{dt}P_i(s)=v_i$ for all $i$, then
--
--   $$
--   v\in\operatorname{conv}\{b_\pi:\pi\in\Pi(X(s))\},\qquad b=\lambda_0 p .
--   $$
--
--   Here $\Pi(x)$ is the set of permutations $\pi$ that rank $x$: $x_i<x_j$ implies $\pi(i)<\pi(j)$. This is the content of the second half of the proof of Proposition 4.1(ii) of Atar–Ichiba (the sets $G^\varepsilon$ and the estimate (31)). There it is shown that the a.e. derivative $\beta$ of $P$ satisfies the inclusion of (SDIR).
--
--   **Formalization Note** The convex hull is the mission's `driftSet (driftB H) (X s)`. The right derivative is `HasDerivWithinAt` on $(s,\infty)$. The deterministic core is the proved theorem `proposition_4_1_ii_drift_inclusion`.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii) (sets G^ε, estimate (31), last paragraph of part ii)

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

theorem proposition_4_1_ii_limit_drift {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Ω' : Type) [mΩ' : MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X L E Sl Pl : Ω' → ℝ → Fin N → ℝ)
    (hcont : ∀ᵐ ω ∂P', ∀ i : Fin N, ContinuousOn (fun t => X ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => L ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => E ω t i) (Set.Ici 0) ∧
      ContinuousOn (fun t => Sl ω t i) (Set.Ici 0) ∧ ContinuousOn (fun t => Pl ω t i) (Set.Ici 0))
    (hlim : CouplingConverges S.P P'
      (fun k ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (Xhat S (φ k) ω t) (Lhat S (φ k) ω t)) (Ehat S (φ k) ω t)) (Shat S (φ k) ω t))
        (PhatSharp H (φ k) ω t))
      (fun ω t => Fin.append (Fin.append (Fin.append (Fin.append
        (X ω t) (L ω t)) (E ω t)) (Sl ω t)) (Pl ω t))) :
    ∀ᵐ ω ∂P', ∀ s : ℝ, 0 ≤ s → ∀ v : Fin N → ℝ,
      (∀ i : Fin N, HasDerivWithinAt (fun t => Pl ω t i) (v i) (Set.Ioi s) s) →
        v ∈ driftSet (driftB H) (X ω s) := by sorry

end RankBasedSDI.LoadBalancing
