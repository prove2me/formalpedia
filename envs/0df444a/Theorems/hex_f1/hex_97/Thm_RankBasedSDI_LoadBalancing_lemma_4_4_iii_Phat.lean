-- Prove2me | Theorems.hex_f1.hex_97.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Phat
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_iii_Phat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:45:39.955171+00:00
-- url     : https://prove2.me/theorems/f197d715-5910-59bb-bbe5-6c98089714f6
-- title:
--   Lemma 4.4(iii): the scaled routing compensators $\hat P^n$ are C-tight
-- statement:
--   This is the first claim of Lemma 4.4(iii) of Atar and Ichiba, for the scaled compensator of the routed load-balancing arrivals.
--
--   For the $n$-th load-balancing system, let $\mathcal R^n_i(s)=\mathrm{rank}(i;X^n(s))$ be the rank of queue $i$ at time $s$, and let $\hat\lambda^n_0=n^{-1/2}\lambda^n_0$. Define
--   $$\hat P^n_i(t)=\hat\lambda^n_0\int_0^t p_{\mathcal R^n_i(s)}\,ds,\qquad t\ge0,\ i\in[N].$$
--   Under the heavy-traffic scaling, in particular $\hat\lambda^n_0\to\lambda_0$ from (2.10), the sequence of $\mathbb R^N$-valued processes $(\hat P^n)_n$ is C-tight. Explicitly, for every $t\ge0$,
--   $$\lim_{K\to\infty}\limsup_{n}P\big(\|\hat P^n\|^*_t>K\big)=0,$$
--   and for every $t\ge0$ and $\varepsilon>0$,
--   $$\lim_{\delta\downarrow0}\limsup_nP\big(w_t(\hat P^n,\delta)>\varepsilon\big)=0.$$
--
--   In the paper this holds because the paths of $\hat P^n$ are $(\lambda_0+1)$-Lipschitz and null at zero for all large $n$. It is one of the inputs to the C-tightness of $\hat A^n=\hat M^n+\hat P^n$ and of $\hat U^n$.
--
--   **Formalization Note** C-tightness is `IsCTight` (the Jacod–Shiryaev VI.3.26 criterion with the $\ell^1$ norm). Only the hypotheses of `LoadBalancingSequence` and `HeavyTraffic` are used.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 4.1, Lemma 4.4(iii) and its proof (p. 13): 'the processes P^n_i are all (lambda_0+1)-Lipschitz, null at zero ... Hence, they are C-tight'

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

theorem lemma_4_4_iii_Phat {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    IsCTight S.P (Phat S) := by sorry

end RankBasedSDI.LoadBalancing
