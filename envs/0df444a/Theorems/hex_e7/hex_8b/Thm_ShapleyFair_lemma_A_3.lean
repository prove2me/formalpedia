-- Prove2me | Theorems.hex_e7.hex_8b.Thm_ShapleyFair_lemma_A_3
-- name    : ShapleyFair.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:19.570667+00:00
-- url     : https://prove2.me/theorems/e78ba242-f06c-515b-a049-bffc7bd8042d
-- title:
--   Lemma A.3 — sampled convex-program optima are near-optimal SVF allocations
-- statement:
--   With probability at least $1-\delta$, every optimal solution of the convex program built from the Appendix A estimates has a feasible allocation component that is $(1+\epsilon)\alpha^*$-SVF.
--
--   Differences from the source:
--   - reading: the allocation of “the optimal solution” → every pair satisfying the semantic optimality predicate; reason: the convex program may have multiple optima, and the proof applies to all of them.
--   - encoding: the printed real-valued sample count $T$ → its natural-number ceiling; reason: a sample tuple has integral length.
--   - encoding: $\alpha^*$ is the attained minimum of utility ratios → the infimum of feasible factors in the division-free SVF predicate; reason: this avoids total division by zero and agrees with the attained source optimum.
-- source:
--   arXiv:2606.16743v1, Lemma A.3, p. 24

import Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel

noncomputable section

namespace ShapleyFair

/-- Lemma A.3 for every optimal solution of the sampled convex program. -/
theorem lemma_A_3 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (ε δ : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hδ : 0 < δ ∧ δ < 1) :
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ x ell,
      IsCPOptimal I (sampleEstimate I ω) x ell →
      Feasible x ∧ IsSVF I ((1 + ε) * optimalRatio I) x} ≥
      1 - δ := by sorry

end ShapleyFair
