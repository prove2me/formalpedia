-- Prove2me | Theorems.hex_de.hex_24.Thm_TargetingNoTransfers_uniform_assignment_benchmark
-- name    : TargetingNoTransfers.uniform_assignment_benchmark
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:03:48.273765+00:00
-- url     : https://prove2.me/theorems/de24602b-5123-5fa5-85b6-51c1a5cd7e5f
-- title:
--   Uniform assignment by good gives a welfare benchmark
-- statement:
--   Fix a group $r$ and a set of goods $B$. The welfare of any optimal supply split dominates the uniform assignment benchmark
--   $$\sum_{i\in B}s_i\eta_{ri}+\sum_{i\notin B}s_i\max_{k\ne r}\eta_{ki}.$$
--   This is the welfare from assigning each good in $B$ to group $r$ and every other good to a best rival group for that good.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix E.1, p. 63, (44)

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.uniform_assignment_benchmark {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N) (hsr : SolvesOuter GP sr) (r : Fin R) :
    ∀ B : Finset (Fin N),
      ∑ i ∈ B, GP.s i * etaGroup GP r i +
      ∑ i ∈ Bᶜ, GP.s i * maxOther (fun k => etaGroup GP k i) r ≤
        ∑ l, groupValue GP l (sr l) := by sorry
