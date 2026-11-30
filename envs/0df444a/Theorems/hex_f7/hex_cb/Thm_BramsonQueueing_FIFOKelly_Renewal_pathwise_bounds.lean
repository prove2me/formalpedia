-- Prove2me | Theorems.hex_f7.hex_cb.Thm_BramsonQueueing_FIFOKelly_Renewal_pathwise_bounds
-- name    : BramsonQueueing.FIFOKelly.Renewal.pathwise_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:25.257204+00:00
-- url     : https://prove2.me/theorems/f7cb47a4-de77-4476-bd23-c2671a4bcba4
-- title:
--   Pathwise growth bounds for queue lengths and residual times
-- statement:
--   Let $\omega$ be a good sample point and suppose the pathwise queueing network equations hold for the process started at $x$. Then for every $t\ge0$:
--
--   1. the number of jobs is at most the initial number plus one more than the renewal count of each active interarrival sequence,
--   $$|z(t)|\le|z(0)|+\sum_{k:\alpha_k>0}\bigl(1+R_{\xi_k}(t)\bigr);$$
--   2. each residual interarrival time satisfies $u_k(t)\le(u_k(0)-t)^++M_{\xi_k}(t)$;
--   3. each residual service time satisfies $v_k(t)\le v_k(0)\mathbf 1\{D_k(t)=0\}+M_{\eta_k}(t)$,
--
--   where $R_\xi(t)=\#\{n\ge1:\xi_0+\dots+\xi_{n-1}\le t\}$ and $M_\xi(t)=\sup\{\xi_n:\xi_0+\dots+\xi_{n-1}\le t\}$ for the interarrival draws $\xi_k$ and service draws $\eta_k$.
--
--   These are the pathwise inputs to the growth bounds of Propositions 4.14 and 4.15.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.4, (4.90), (4.94), (4.96), printed pp. 118-120 (PDF 126-128)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem Renewal.pathwise_bounds {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) (ω : Ω)
    (hg : GoodPrimitives N.parameters N.primitives ω) (x : S) (hQ : QNEquations N x ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ((stateAt N x ω t).jobs.length : ℝ≥0∞) ≤ ((N.coordinates x).val.jobs.length : ℝ≥0∞) +
        ∑ k, (if 0 < N.parameters.data.lam k then
          1 + renewalCount (fun i => N.primitives.draw 0 k i ω) t else 0) ∧
    (∀ k, ENNReal.ofReal |(stateAt N x ω t).u k| ≤
        ENNReal.ofReal ((N.coordinates x).val.u k - t) +
          renewalMax (fun i => N.primitives.draw 0 k i ω) t) ∧
    (∀ k, ENNReal.ofReal |(stateAt N x ω t).v k| ≤
        (if departedAt N x ω t k = 0 then ENNReal.ofReal ((N.coordinates x).val.v k) else 0) +
          renewalMax (fun i => N.primitives.draw 1 k i ω) t) := by sorry

end BramsonQueueing.FIFOKelly
