-- Prove2me | Theorems.hex_ef.hex_bc.Thm_DynamicPFClustering_lemma_5_6
-- name    : DynamicPFClustering.lemma_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:32.740692+00:00
-- url     : https://prove2.me/theorems/efbc1d40-4a2f-51ac-b973-d1e92914b740
-- title:
--   Lemma 5.6 — each cycle insertion remains close to a selected center (corrected: beta > 1)
-- statement:
--   Fix a regular cycle and $\beta>1$. If an agent is inserted at round $t''$ in the cycle, then at every later round $t$ of that cycle some selected center is within $(4+2\beta+2/(\beta-1))R_h(i_a(t'');\bar N(t''))$ of that agent.
--
--   Differences from the source:
--   - correction: $\beta>1$ is explicit because the bound is undefined at $\beta=1$.
--   - reading: ValidGroupUpdate uses the Section 5 parameter $\beta$; Algorithm 5's literal $2$ is its final-theorem specialization.
-- source:
--   arXiv:2612.10239v1, Lemma 5.6, p. 22 (PDF 22)

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 5.6, arXiv:2612.10239v1, p. 22. -/
theorem lemma_5_6 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {mode : DynamicMode} {k : ℕ} (run : DynamicExecution P mode k)
    (hbeta : 1 < run.beta) {tStart tInserted t : ℕ}
    (hstart : run.firstCycle ≤ tStart ∧ (tStart - run.firstCycle) % k = 0)
    (hrange : tStart ≤ tInserted ∧ tInserted ≤ t ∧ t < tStart + k)
    (hinsert : (run.round tInserted).updateKind = .insertion) :
    ∃ c ∈ (run.round t).after.centers,
      dist (P.location (run.round tInserted).changedAgent) c ≤
        (4 + 2 * run.beta + 2 / (run.beta - 1)) *
          P.localRadius (run.round tInserted).afterUpdate.working
            (run.round tInserted).afterUpdate.h (run.round tInserted).changedAgent := by sorry

end DynamicPFClustering
