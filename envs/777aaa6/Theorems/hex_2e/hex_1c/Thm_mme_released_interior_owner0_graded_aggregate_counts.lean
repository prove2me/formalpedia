-- Prove2me | Theorems.hex_2e.hex_1c.Thm_mme_released_interior_owner0_graded_aggregate_counts
-- name    : mme_released_interior_owner0_graded_aggregate_counts
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T04:42:50.778664+00:00
-- url     : https://prove2.me/theorems/2e1c0049-517e-4879-8a90-6f419c7469b3
-- title:
--   Exact regional marginal aggregation for owner 0
-- statement:
--   For owner 0, every interior recipe and every word of the required parent grade, the released global marginal count equals the sum of the six alpha-weighted independent child marginal products. Counts are natural numbers before normalization; this certificate makes no extraction or matrix exponent claim.
-- source:
--   Exact released global and regional profile data.

import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
import Definitions.hex_38.hex_3e.Def_mme_complete_split_concatenation
open BigOperators MME MME.ReleasedInterior MME.RecursiveYZ MME.MoreAsymmetryExactSeed MME.CompleteSplit

theorem mme_released_interior_owner0_graded_aggregate_counts (s : Fin 45) :
    (seed 0 s).boundary = [] →
    ∀ (i : Fin 3) (w : CompleteWord 3),
      (∑ h, (w h).val) = parent s 0 i →
      ((ReleasedGlobal.jointRows 0 s).map
      (fun p => if ReleasedGlobal.atom p.1 i = w then p.2 else 0)).sum =
    ∑ r : Fin 6, (seed 0 s).region.getD r.val 0 *
      ∑ c : Split s, splitWeight 0 s r c *
        childMarginal 0 s r c i ((completeWordSplitEquiv 2 (by decide)) w).1 *
        childMarginal 0 s r (complement (parent_total s r) c) i
          ((completeWordSplitEquiv 2 (by decide)) w).2 := by sorry
