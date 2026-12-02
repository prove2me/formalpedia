-- Prove2me | Theorems.hex_db.hex_d5.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_limit_identity
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_limit_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:07:52.207893+00:00
-- url     : https://prove2.me/theorems/dbd5f928-b300-5193-a7bd-4566dc6d2790
-- title:
--   Prop 4.1(ii): limit identity $(X_i,L_i)=\Gamma(U_i)$ and Lipschitz drift
-- statement:
--   **The limit identity and Skorokhod regulation in Proposition 4.1(ii).**
--
--   Assume heavy traffic and $(\mathrm{IC}_0)$. Let $\varphi$ be a strictly increasing sequence. Suppose $(X,L,E,S,P)$ is a process on a probability space $(\Omega',\mathcal F',P')$ with almost surely continuous paths on $[0,\infty)$, and suppose it is a coupling limit (Skorokhod representation, locally uniform a.s. convergence) of
--
--   $$
--   (\hat X^{\varphi(k)},\hat L^{\varphi(k)},\hat E^{\varphi(k)},\hat S^{\varphi(k)},\hat P^{\#,\varphi(k)}),\qquad k\to\infty .
--   $$
--
--   Write $m_i=\hat\lambda_i-\hat\mu_i$ and
--
--   $$
--   U_i(t)=X_i(0)+E_i(t)-S_i(t)+m_it+P_i(t).
--   $$
--
--   Then almost surely, for every $i\in[N]$:
--
--   1. $E_i(0)=S_i(0)=P_i(0)=0$;
--   2. $P_i$ is $\lambda_0$-Lipschitz on $[0,\infty)$;
--   3. for all $t\ge 0$, $(X_i,L_i)=\Gamma(U_i)$, that is,
--
--   $$
--   L_i(t)=\sup_{0\le s\le t}\big(-U_i(s)\big)^+,\qquad X_i(t)=U_i(t)+L_i(t).
--   $$
--
--   These are the identities established in the proof of Proposition 4.1(ii) of Atar–Ichiba. They come from passing to the limit in the prelimit relation $(\hat X^n_i,\hat L^n_i)=\Gamma(\hat U^n_i)$: the error terms $\hat M^n_i$, $\hat P^n_i-\hat P^{\#,n}_i$ and $\hat S^n_i(T^n_i)-\hat S^n_i$ vanish, and $\Gamma$ is continuous. Here $\sigma_iB_i=E_i-S_i$, and the initial value $X_0$ of the paper equals $X(0)$ almost surely.
--
--   **Formalization Note** The Skorokhod regulator is the mission's `skorokhodReg`, $\sup_{s\in[0,t]}\max(-y(s),0)$. Coupling convergence is the mission's `CouplingConverges`.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii) (display U_i(t)=X_{0,i}+σ_iB_i(t)+P_i(t)+m_it and (X_i,L_i)=Γ(U_i))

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

theorem proposition_4_1_ii_limit_identity {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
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
    ∀ᵐ ω ∂P', ∀ i : Fin N,
      E ω 0 i = 0 ∧ Sl ω 0 i = 0 ∧ Pl ω 0 i = 0 ∧
      LipschitzOnWith (Real.toNNReal H.lam0) (fun t => Pl ω t i) (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        L ω t i = skorokhodReg
          (fun s => X ω 0 i + E ω s i - Sl ω s i + driftM H i * s + Pl ω s i) t ∧
        X ω t i = X ω 0 i + E ω t i - Sl ω t i + driftM H i * t + Pl ω t i + L ω t i := by sorry

end RankBasedSDI.LoadBalancing
