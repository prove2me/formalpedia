-- Prove2me | Theorems.hex_ed.hex_d2.Thm_BramsonQueueing_Fluid_Aux_harris_recurrent_of_drift
-- name    : BramsonQueueing.Fluid.Aux.harris_recurrent_of_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:26.068937+00:00
-- url     : https://prove2.me/theorems/edd2252d-3c65-4972-a0a8-db53d4fd61ea
-- title:
--   Harris recurrence from multiplicative drift
-- statement:
--   Let $X$ be a right-continuous strong Markov process on a locally compact separable metric space $S$, with transition kernels $P^t(x,\cdot)$, and suppose that all initial states use one common probability measure $\mu$. Let $V:S\to[0,\infty)$ be such that every sublevel set $\{V\le\kappa\}$, $\kappa>0$, is petite, and suppose there are $c>0$, $\varepsilon\in(0,1)$, $\kappa_0>0$ such that, with $m(x)=\max(V(x),\kappa_0)$,
--   $$\int V\,dP^t(x,\cdot)\le(1-\varepsilon)\,m(x)\qquad\text{whenever } c\,m(x)\le t\le 2c\,m(x).$$
--
--   Then $X$ is Harris recurrent: there is a nonzero $\sigma$-finite measure $\varphi$ on $S$ such that for every measurable $A$ with $\varphi(A)>0$ and every initial state $x$, the occupation time $\int_0^\infty \mathbf 1_A(X^x(t))\,dt$ is infinite almost surely.
--
--   This is the recurrence half of the Multiplicative Foster Criterion (Bramson, Proposition 4.6), in the form used in the proof of Theorem 4.16.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950, Springer 2008, https://doi.org/10.1007/978-3-540-68896-9, Ch. 4, Prop. 4.6 (p. 94) and proof of Thm 4.16 (pp. 122-124)

import Definitions.hex_9b.hex_ec.Def_BramsonQueueing_Fluid_MarkovProcess

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BramsonQueueing.Fluid

theorem Aux.harris_recurrent_of_drift {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (p : MarkovProcess S Ω) (μ : Measure Ω) (hμ : ∀ x, p.law x = μ)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite p {x | V x ≤ κ})
    (hdrift : (∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(p.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))) :
    Harris p := by sorry

end BramsonQueueing.Fluid
