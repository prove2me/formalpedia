-- Prove2me | Theorems.hex_df.hex_10.Thm_Kyprianou_Ch06_Bridges_exponentialClockSmallPathPositiveProbabilityV2
-- name    : Kyprianou.Ch06.Bridges.exponentialClockSmallPathPositiveProbabilityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:57:24.833719+00:00
-- url     : https://prove2.me/theorems/df102efb-bcb9-4bc4-9ecf-5ec2a965e60e
-- title:
--   Positive probability of a small path at an independent exponential horizon
-- statement:
--   Right continuity at zero gives a countable union of measurable small-path cylinder events of full measure. One has positive probability. Independence of the full path and clock gives positive mass to its intersection with a strictly shorter clock; right continuity extends the dense-time bound.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An independent exponential clock has positive probability of observing
a path which remains uniformly close to zero up to the clock. -/
theorem Kyprianou.Ch06.Bridges.exponentialClockSmallPathPositiveProbabilityV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hzero : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (q : Nat → NNReal) (hq : Dense (range q))
    (eps : Real) (hε : 0 < eps) :
    0 < P {w | ∀ t : NNReal, t ≤ e w → |X t w| ≤ eps} := by
  sorry
