-- Prove2me | Theorems.hex_ef.hex_f2.Thm_PowerOfDUniversality_Fluid_jsqd_tendsto_in_prob
-- name    : PowerOfDUniversality.Fluid.jsqd_tendsto_in_prob
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:02.132731+00:00
-- url     : https://prove2.me/theorems/eff24ff8-602c-5e70-b560-311f79a7c896
-- title:
--   JSQ$(d(N))$ fluid paths converge in probability to a solution of (2.1)
-- statement:
--   Consider the setting of Theorem 2.1. For $j\ge0$ the $j$-th system has $N=j+1$ servers, buffer $b\ge1$ and arrival rate $\lambda_j\ge0$, with $\lambda_j/(j+1)\to\lambda\in[0,1)$. It uses JSQ$(d_j)$ with $1\le d_j\le j+1$ and $d_j\to\infty$. Its initial occupancy vector $Q^{(j)}(0)$ is deterministic, with $q^{(j)}(0)=Q^{(j)}(0)/(j+1)\to q^\infty\in\mathbb S$ in $\ell^1$.
--
--   Then there is a deterministic path $q^\star:[0,\infty)\to\mathbb S$ solving the fluid equations (2.1), that is, for $1\le i\le b$ and $t\ge0$,
--
--   $$
--   q^\star_i(t)=q^\infty_i+\lambda\int_0^t p_{i-1}(q^\star(s))\,ds-\int_0^t\big(q^\star_i(s)-q^\star_{i+1}(s)\big)\,ds ,
--   $$
--
--   such that the fluid-scaled JSQ$(d_j)$ occupancy processes $q^{(j)}$ converge to $q^\star$ uniformly on compact time intervals in probability in $\ell^1$:
--
--   $$
--   \forall\,T\ge0,\ \varepsilon>0:\qquad \mathbb P\Big(\sup_{0\le t\le T}\big\|q^{(j)}(t)-q^\star(t)\big\|_{1}\ge\varepsilon\Big)\xrightarrow[j\to\infty]{}0 .
--   $$
--
--   This is the deterministic-limit (convergence in probability) form of Theorem 2.1. Since the limit is deterministic and continuous, it implies the subsequential weak-convergence statement of the theorem.
--
--   **Formalization Note** The probability is the outer measure of the event, and the supremum is taken in $[0,\infty]$, so no measurability side condition is needed in the statement.
-- source:
--   Mukherjee, Borst, van Leeuwaarden, Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, Theorem 2.1 (p. 5) and the fluid equations (2.1)/(4.5); in-probability (deterministic-limit) form of the conclusion of Theorem 2.1

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace PowerOfDUniversality.Fluid

theorem jsqd_tendsto_in_prob (b : ℕ∞) (hb : 1 ≤ b) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (lamN : ℕ → ℝ) (hlamN : ∀ j, 0 ≤ lamN j)
    (hlim : Tendsto (fun j => lamN j / ((j : ℝ) + 1)) atTop (𝓝 lam))
    (d : ℕ → ℕ) (hd : ∀ j, 1 ≤ d j ∧ d j ≤ j + 1) (hdinf : Tendsto d atTop atTop)
    (qinf : ℕ → ℝ) (hqinf : qinf ∈ FluidSpace b) (Q0 : ℕ → ℕ →₀ ℕ)
    (hQ0 : Tendsto (fun j => l1dist (scaledOcc (j + 1) (Q0 j)) qinf) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (sys : ∀ j, System P (j + 1) b (lamN j)) (hsys : ∀ j ω, (sys j).Q0 ω = Q0 j) :
    ∃ q : ℝ → ℕ → ℝ, IsFluidSolution b lam qinf q ∧
      ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun j => P {ω | ENNReal.ofReal ε ≤
          supDistL1 (fun t => (sys j).fluid (jsqd (j + 1) (d j)) ω t) q T}) atTop (𝓝 0) := by sorry

end PowerOfDUniversality.Fluid
