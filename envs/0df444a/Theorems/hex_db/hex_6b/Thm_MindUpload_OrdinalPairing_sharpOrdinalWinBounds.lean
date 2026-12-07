-- Prove2me | Theorems.hex_db.hex_6b.Thm_MindUpload_OrdinalPairing_sharpOrdinalWinBounds
-- name    : MindUpload.OrdinalPairing.sharpOrdinalWinBounds
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T04:32:58.064056+00:00
-- url     : https://prove2.me/theorems/db6b9834-f851-56f7-815f-4e9efae59131
-- title:
--   Sharp bounds on paired decoder wins from three-outcome marginal counts
-- statement:
--   NeuroCore reports total, answered and correct windows by participant-overlap stratum. Consider a fixed evaluation stratum and two decoders evaluated on the same windows. Suppose only their aggregate reports remain, so it is not known which outcome of one decoder went with which outcome of the other. A prespecified policy ranks the three outcomes as $0=$ wrong, $1=$ abstain and $2=$ correct. For $i \in \{0,1,2\}$, let $a_i$ and $b_i$ be the nonnegative integer counts for decoders A and B. The two count triples have the same total. A compatible pairing is a $3\times3$ table of nonnegative integers with these row and column sums. A strict A win is a window with A's outcome higher than B's.
--
--   Prove that the number of strict A wins over all compatible tables has sharp lower and upper bounds
--   $$
--   L=\max\{0,\ a_2-b_2,\ a_1+a_2-b_1-b_2\},\qquad
--   U=\min\{a_1+a_2,\ b_0+b_1,\ a_2+b_0\}.
--   $$
--   Both endpoints must be attainable by integer tables for every compatible pair of margins, including an empty stratum. In Lean, the cells contributing to A's win count are $t_{10},t_{20},t_{21}$.
--
--   This is the integer-count, three-outcome version of sharp ordinal bounds (Lu, Ding and Dasgupta, 2018, doi:10.3102/1076998618776435) applied to a decoder report. It measures the information lost when per-window pairing is absent, conditional on the stated preference for abstaining over a wrong prediction. It does not establish a causal effect, a confidence interval, or superiority on new participants.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Int.Basic

namespace MindUpload.OrdinalPairing

theorem sharpOrdinalWinBounds (a0 a1 a2 b0 b1 b2 : ℤ)
    (hn : 0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2)
    (ht : a0+a1+a2 = b0+b1+b2) :
    let feasible := fun k : ℤ =>
      ∃ t00 t01 t02 t10 t11 t12 t20 t21 t22 : ℤ,
        (0 ≤ t00 ∧ 0 ≤ t01 ∧ 0 ≤ t02 ∧ 0 ≤ t10 ∧ 0 ≤ t11 ∧
          0 ≤ t12 ∧ 0 ≤ t20 ∧ 0 ≤ t21 ∧ 0 ≤ t22) ∧
        t00+t01+t02 = a0 ∧ t10+t11+t12 = a1 ∧ t20+t21+t22 = a2 ∧
        t00+t10+t20 = b0 ∧ t01+t11+t21 = b1 ∧ t02+t12+t22 = b2 ∧
        t10+t20+t21 = k
    let lower := max 0 (max (a2-b2) (a1+a2-b1-b2))
    let upper := min (a1+a2) (min (b0+b1) (a2+b0))
    (∀ k : ℤ, feasible k → lower ≤ k ∧ k ≤ upper) ∧
      feasible lower ∧ feasible upper := by sorry

end MindUpload.OrdinalPairing
