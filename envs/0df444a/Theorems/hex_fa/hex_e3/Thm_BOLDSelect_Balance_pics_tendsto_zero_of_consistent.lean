-- Prove2me | Theorems.hex_fa.hex_e3.Thm_BOLDSelect_Balance_pics_tendsto_zero_of_consistent
-- name    : BOLDSelect.Balance.pics_tendsto_zero_of_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:52:00.018025+00:00
-- url     : https://prove2.me/theorems/fae33a04-aabb-5adf-9ed1-9bd840343a9a
-- title:
--   Consistency and the SLLN imply that the probability of incorrect selection tends to $0$
-- statement:
--   If an allocation rule is consistent and the observations obey the strong law of large numbers, the probability of incorrect selection tends to zero.
--
--   Let $\{W^k_x\}$ be measurable observations of $M$ alternatives and let $x^0,x^1,\dots$ be a sequence of measurable allocation decisions. Write $N^n_x$ for the sample counts and $\theta^n_x$ for the sample means, with an arbitrary initial value $\theta^0_x$ while $N^n_x=0$. Let $x^*$ be the unique best alternative, $\mu_x<\mu_{x^*}$ for $x\ne x^*$. Assume that, almost surely,
--
--   1. $N^n_x\to\infty$ for every $x$ (consistency, as in Theorem 1 of the paper);
--   2. $\frac1k\sum_{j<k}W^j_x\to\mu_x$ for every $x$ (strong law of large numbers).
--
--   Then
--
--   $$
--   \lim_{n\to\infty}\mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)=0 .
--   $$
--
--   This is the basic link between the consistency result (Theorem 1, p. 3374) and the probability of incorrect selection $\mathbb P(x^{*,n}\ne x^*)$ that motivates the paper (p. 3369). Consistency makes every sample mean converge to its true value, so the best alternative is eventually the unique sample leader. It also shows that, for families where consistency fails (e.g. Poisson outputs), a non-vanishing probability of incorrect selection can only come from the failure of consistency.
--
--   **Formalization Note** The allocation decisions `X n` are assumed measurable, so that the events have well-defined probabilities. The measure only needs to be finite. No BOLD-specific property of the allocation is used.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection P(x^{*,n} != x^*), p. 3369; Section 4: Theorem 1 (consistency), p. 3374

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pics_tendsto_zero_of_consistent {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (W : Fin M → ℕ → Ω → ℝ) (hWm : ∀ x k, Measurable (W x k))
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (θ0 : Fin M → ℝ)
    (μ : Fin M → ℝ) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hcons : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop)
    (hlln : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ)) atTop (𝓝 (μ x))) :
    Tendsto (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop (𝓝 0) := by sorry

end BOLDSelect.Balance
