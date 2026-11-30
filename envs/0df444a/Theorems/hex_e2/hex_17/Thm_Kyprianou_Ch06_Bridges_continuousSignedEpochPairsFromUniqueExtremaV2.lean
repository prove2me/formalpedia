-- Prove2me | Theorems.hex_e2.hex_17.Thm_Kyprianou_Ch06_Bridges_continuousSignedEpochPairsFromUniqueExtremaV2
-- name    : Kyprianou.Ch06.Bridges.continuousSignedEpochPairsFromUniqueExtremaV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:28:51.674125+00:00
-- url     : https://prove2.me/theorems/e217ae3a-b8f1-51c4-a97c-6e71651cf641
-- title:
--   Continuous signed epoch-height independence and reversal from unique extrema
-- statement:
--   At unique completed extrema, the geometric-grid maximum, complementary minimum and endpoint converge almost surely. The discrete signed-pair independence and reversal laws survive the joint limits. This uses strict preceding grids and complementary tie conventions.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Discrete signed-factor independence and reversal pass to the actual
continuous epoch-height laws at paths with unique completed extrema. -/
theorem Kyprianou.Ch06.Bridges.continuousSignedEpochPairsFromUniqueExtremaV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e g u : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (hgeom : ∀ᵐ w ∂P,
      0 < e w ∧ g w ≤ e w ∧
      BddAbove ((fun t => X t w) '' Icc 0 (e w)) ∧
      BddAbove ((fun t => -X t w) '' Icc 0 (e w)) ∧
      (∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t) ∧
      ContinuousWithinAt (fun r => X r w) (Iio (e w)) (e w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => X t w) '' Icc 0 (e w))-eps < X v w) → r = g w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => -X t w) '' Icc 0 (e w))-eps < -X v w) → r = u w)) :
    let high := fun w => sSup ((fun t => X t w) '' Icc 0 (e w))
    let low := fun w => -sSup ((fun t => -X t w) '' Icc 0 (e w))
    let pos := fun w => ((g w : Real),high w)
    let neg := fun w => (((e w-g w : NNReal) : Real), X (e w) w-high w)
    let rev := fun w => ((u w : Real),low w)
    AEMeasurable pos P ∧ AEMeasurable neg P ∧ AEMeasurable rev P ∧
      IndepFun pos neg P ∧ IdentDistrib neg rev P P := by
  sorry
