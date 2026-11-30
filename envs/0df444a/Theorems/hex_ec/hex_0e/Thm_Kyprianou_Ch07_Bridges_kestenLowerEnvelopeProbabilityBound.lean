-- Prove2me | Theorems.hex_ec.hex_0e.Thm_Kyprianou_Ch07_Bridges_kestenLowerEnvelopeProbabilityBound
-- name    : Kyprianou.Ch07.Bridges.kestenLowerEnvelopeProbabilityBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:32:04.567396+00:00
-- url     : https://prove2.me/theorems/ec0ed53d-a409-5832-8b5a-7d690e180595
-- title:
--   Kesten uniform lower-envelope bound for IID nonnegative sums
-- statement:
--   Partition the possible small-average index into dyadic block lengths. At each dyadic length the sum is a sum of IID blocks; the Kesten Chebyshev bound is summable geometrically. The probability of any later small average is at most 32 times the probability of a small initial block.
-- source:
--   Kesten (1970), Lemma 3, equations (4.14)-(4.16).

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.kestenLowerEnvelopeProbabilityBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w) (k : Nat) (hk : 0 < k) (x : Real) (hx : 0 < x) :
    let S := fun n w => ∑ i ∈ Finset.range n, Z i w
    P {w | ∃ n : Nat, k ≤ n ∧ S n w / (n:Real) < x / (4*(k:Real))} ≤
      32 * P {w | S k w < x} := by
  sorry
