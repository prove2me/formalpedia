-- Prove2me | Theorems.hex_ff.hex_63.Thm_ListReplicableBias_LowerBound_transcriptLaw_isProbabilityMeasure
-- name    : ListReplicableBias.LowerBound.transcriptLaw_isProbabilityMeasure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:26.158389+00:00
-- url     : https://prove2.me/theorems/ff638050-882b-45bc-b8c8-7e625b39826f
-- title:
--   The adaptive transcript law is a probability measure
-- statement:
--   Let $A$ be an adaptive $N$-toss sampling algorithm for $d$ coins, with internal seed $W\sim\mu$ on a probability space $\Omega$ and coin choices $I_t=I_t(W,X_1,\dots,X_{t-1})$. For a bias vector $p\in[0,1]^d$, the transcript law $P_p$ on $\Omega\times\{0,1\}^N$ is defined by its density
--
--   $$
--   \frac{dP_p}{d(\mu\otimes\#)}(w,x)=\prod_{t=1}^{N} p_{I_t}^{x_t}(1-p_{I_t})^{1-x_t}
--   $$
--
--   with respect to the seed law times counting measure. Then $P_p$ is a probability measure: $P_p(\Omega\times\{0,1\}^N)=1$.
--
--   This is the basic normalization fact behind every probability statement about adaptive coin sampling in Appendix B of the source; it holds because the factor for the last toss sums to one over its outcome for every fixed history.
-- source:
--   Chen–Bastan–Pavan–Vinodchandran, The Price of List Replicability: Tight Bounds for Bias Estimation, STOC 2027 submission #681, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/681.pdf, Appendix B, PDF p. 15 (definition of the transcript distribution P on H_N)

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ListReplicableBias.LowerBound

/-- Appendix B, PDF p. 15: for biases in the unit cube the transcript law is a
probability measure (summing out the last toss, each Bernoulli factor sums to one). -/
theorem transcriptLaw_isProbabilityMeasure {d N : ℕ} (A : SamplingAlgorithm d N)
    (p : Fin d → ℝ) (hp : p ∈ cube d 0 1) :
    IsProbabilityMeasure (transcriptLaw A p) := by sorry

end ListReplicableBias.LowerBound
