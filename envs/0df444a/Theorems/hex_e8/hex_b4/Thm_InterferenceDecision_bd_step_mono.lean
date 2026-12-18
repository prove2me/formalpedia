-- Prove2me | Theorems.hex_e8.hex_b4.Thm_InterferenceDecision_bd_step_mono
-- name    : InterferenceDecision.bd_step_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.500108+00:00
-- url     : https://prove2.me/theorems/e8b43492-7f8e-53ac-a638-55bb626d073e
-- title:
--   Stochastic monotonicity of one customer step
-- statement:
--   Let the platform satisfy the standing assumptions. Let $q,q'$ be booking probability vectors with $0\le q(k)\le q'(k)\le 1$ for all $k$ and $q(K)=q'(K)=0$. Let $\mu,\nu$ be vectors on $\{0,\dots,K\}$ with $\nu\ge 0$, equal total mass, and $\sum_{k'\ge k}\mu(k')\le\sum_{k'\ge k}\nu(k')$ for every $k$. Then, writing $\mu^{\dagger}_q$ for the result of the booking step (48) with probabilities $q$ and $M$ for the interarrival kernel (50),
--
--   $$\sum_{k'\ge j}(\mu^{\dagger}_q M)(k')\;\le\;\sum_{k'\ge j}(\nu^{\dagger}_{q'} M)(k')\qquad\text{for every } j.$$
--
--   In words: one customer step is stochastically monotone in the state distribution, and more booking (larger $q$) yields a stochastically larger state. This is the engine of the dominance arguments of Proposition B.1 and Theorem 5.1.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, Appendix B.3, proof of Proposition B.1 (pp. 62-65), monotonicity of the recursion (48)-(50)

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Stochastic monotonicity of one customer step (48)-(50): if `μ` is dominated by `ν` tail by tail
(equal total mass, `ν ≥ 0`) and the booking probabilities satisfy `0 ≤ q ≤ q' ≤ 1` with `q(K) = q'(K) = 0`,
then the law after a step from `μ` with `q` is dominated tail by tail by the law after a step from `ν`
with `q'`. -/
theorem bd_step_mono {K : ℕ} (P : Platform K) (hP : P.Valid) (q q' : Fin (K + 1) → ℝ)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hq' : ∀ k, 0 ≤ q' k ∧ q' k ≤ 1) (hqq : ∀ k, q k ≤ q' k)
    (hqK : q (Fin.last K) = 0) (hqK' : q' (Fin.last K) = 0)
    (μ ν : Fin (K + 1) → ℝ) (hν : ∀ k, 0 ≤ ν k) (hsum : ∑ k, μ k = ∑ k, ν k)
    (hdom : ∀ k, tailSum μ k ≤ tailSum ν k) (j : Fin (K + 1)) :
    tailSum (fun k' => ∑ m, Platform.bookStep μ q m * P.interKernel m k') j ≤
      tailSum (fun k' => ∑ m, Platform.bookStep ν q' m * P.interKernel m k') j := by sorry

end InterferenceDecision
