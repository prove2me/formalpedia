-- Prove2me | solution 1 for mme_released_interior_owner3_graded_aggregate_counts
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-23T04:44:41.010346+00:00
-- url     : https://prove2.me/submissions/d73af760-a235-456d-a9c6-c67a96b58e3c

import Theorems.hex_04.hex_45.Thm_mme_released_interior_owner3_graded_aggregate_counts_lower
import Theorems.hex_08.hex_73.Thm_mme_released_interior_owner3_graded_aggregate_counts_upper
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
import Definitions.hex_38.hex_3e.Def_mme_complete_split_concatenation
open BigOperators MME MME.ReleasedInterior MME.RecursiveYZ MME.MoreAsymmetryExactSeed MME.CompleteSplit

theorem solution (s : Fin 45) :
    (seed 3 s).boundary = [] →
    ∀ (i : Fin 3) (w : CompleteWord 3),
      (∑ h, (w h).val) = parent s 0 i →
      ((ReleasedGlobal.jointRows 3 s).map
      (fun p => if ReleasedGlobal.atom p.1 i = w then p.2 else 0)).sum =
    ∑ r : Fin 6, (seed 3 s).region.getD r.val 0 *
      ∑ c : Split s, splitWeight 3 s r c *
        childMarginal 3 s r c i ((completeWordSplitEquiv 2 (by decide)) w).1 *
        childMarginal 3 s r (complement (parent_total s r) c) i
          ((completeWordSplitEquiv 2 (by decide)) w).2 := by
  by_cases hs : s.val < 25
  · exact mme_released_interior_owner3_graded_aggregate_counts_lower s hs
  · exact mme_released_interior_owner3_graded_aggregate_counts_upper s (Nat.le_of_not_gt hs)


#print axioms solution
