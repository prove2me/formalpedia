-- Prove2me | Theorems.hex_fe.hex_c7.Thm_Kyprianou_Ch07_Bridges_kestenSmallIndependentBlockSumBound
-- name    : Kyprianou.Ch07.Bridges.kestenSmallIndependentBlockSumBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:21:37.832797+00:00
-- url     : https://prove2.me/theorems/fec7dfca-6fb9-5488-bc38-8a63ed755acb
-- title:
--   Kesten small-sum bound for independent nonnegative blocks
-- statement:
--   For a block sum below half the threshold times the block count, more than half the blocks must be below the threshold. Their independent indicator count has mean mq and variance at most mq. Since q≤1/4, the deviation from the mean is at least m/4. Chebyshev gives the required 16q/m bound.
-- source:
--   Kesten (1970), The Limit Points of a Normalized Random Walk, Lemma 3, (4.14)–(4.16).

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.kestenSmallIndependentBlockSumBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ i,Measurable (Z i))
    (hi : iIndepFun Z P) (hnon : ∀ i w,0 ≤ Z i w)
    (x : Real) (hx : 0 < x) (q : Real) (hq : q ≤ 1/4)
    (hLaw : ∀ i,(P {w | Z i w < x}).toReal=q)
    (m : Nat) (hmpos : 0 < m) :
    P {w | (∑ i ∈ Finset.range m,Z i w) < (m:Real)*x/2} ≤
      ENNReal.ofReal (16*q/(m:Real)) := by
  sorry
