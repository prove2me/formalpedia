-- Prove2me | Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
-- name    : BOLDSelect.Balance.sampleMean_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:17:12.019658+00:00
-- url     : https://prove2.me/theorems/f0c67aef-c230-5974-bc26-50daa3252756
-- title:
--   Law of large numbers along the sample counts: $N^n_x\to\infty\Rightarrow\theta^n_x\to\mu_x$
-- statement:
--   Fix an alternative $x$ with observation path $(w_{x,k})_{k\ge0}$, an allocation sequence $x^0,x^1,\dots$, the sample sizes $N^n_x$ and the sample means $\theta^n_x$ (with an arbitrary initial value $\theta^0_x$ while $N^n_x=0$). Suppose that the running averages of the samples converge,
--
--   $$\frac1k\sum_{j<k}w_{x,j}\longrightarrow\mu_x\qquad(k\to\infty),$$
--
--   and that $x$ is sampled infinitely often, $N^n_x\to\infty$. Then
--
--   $$\theta^n_x\longrightarrow\mu_x\qquad(n\to\infty).$$
--
--   This is the form of the law of large numbers used throughout §4 of the paper ("Because the law of large numbers applies to all such alternatives", p. 3374). Under an adaptive allocation, the sample mean of $x$ at time $n$ is the average of the first $N^n_x$ entries of the observation path of $x$. So the strong law for the path, together with $N^n_x\to\infty$, gives convergence of the plug-in estimates even though $N^n_x$ is random and data-dependent.
--
--   **Formalization Note** The statement is pathwise: the path $w$ is deterministic and the strong law is a hypothesis about it. On a probability space it holds almost surely for an i.i.d. observation array.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374 ("Because the law of large numbers applies to all such alternatives"), sample means defined on p. 3370

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- If the running averages of the samples of `x` converge to `μx` and `x` is sampled infinitely
often (`N^n_x → ∞`), then the sample means `θ^n_x` converge to `μx`. -/
theorem sampleMean_tendsto {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (x : Fin M) (μx : ℝ)
    (hLLN : Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop (𝓝 μx))
    (hN : Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => sampleMean θ0 w xs n x) atTop (𝓝 μx) := by sorry

end BOLDSelect.Balance
