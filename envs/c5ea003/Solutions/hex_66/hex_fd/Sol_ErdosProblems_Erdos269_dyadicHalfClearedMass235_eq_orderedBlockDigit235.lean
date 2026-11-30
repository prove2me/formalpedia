-- Prove2me | solution 1 for ErdosProblems.Erdos269.dyadicHalfClearedMass235_eq_orderedBlockDigit235
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T18:42:50.45786+00:00
-- url     : https://prove2.me/submissions/5e40fc23-1fd8-499a-95eb-ce20270ca60d

import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Definitions.hex_df.hex_f9.Def_ErdosProblems_Erdos269_DyadicBlockMassIdentity
import Definitions.hex_9f.hex_10.Def_ErdosProblems_Erdos269_DyadicBlockThresholdPartition
import Theorems.hex_58.hex_f6.Thm_ErdosProblems_Erdos269_dyadicBeforeBothThresholdsCount235_eq_five
import Theorems.hex_05.hex_a6.Thm_ErdosProblems_Erdos269_dyadicBeforeBothThresholdsCount235_eq_three
import Theorems.hex_0d.hex_aa.Thm_ErdosProblems_Erdos269_dyadicHalfClearedMass235_eq_thresholdCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős #269: all-scale internal-threshold partition

The preceding block-mass module proves that every cleared dyadic-shell term is
`2` times an odd suffix product.  Here that suffix is identified pointwise and
then summed: the only tests are whether the smooth point lies before the unique
internal `3`-power and `5`-power thresholds.
-/

namespace ErdosProblems.Erdos269
open scoped BigOperators
end ErdosProblems.Erdos269

open scoped BigOperators
open ErdosProblems in
open ErdosProblems.Erdos269 in
theorem solution (a : ℕ) :
    dyadicHalfClearedMass235 a = dyadicOrderedBlockDigit235 a := by
  rw [dyadicHalfClearedMass235_eq_thresholdCounts]
  unfold dyadicOrderedBlockDigit235
  by_cases horder : 3 ^ Nat.log 3 (2 ^ (a + 1)) ≤
      5 ^ Nat.log 5 (2 ^ (a + 1))
  · rw [if_pos horder, dyadicBeforeBothThresholdsCount235_eq_three horder]
    omega
  · have hreverse : 5 ^ Nat.log 5 (2 ^ (a + 1)) ≤
        3 ^ Nat.log 3 (2 ^ (a + 1)) := by omega
    rw [if_neg horder, dyadicBeforeBothThresholdsCount235_eq_five hreverse]
    omega
