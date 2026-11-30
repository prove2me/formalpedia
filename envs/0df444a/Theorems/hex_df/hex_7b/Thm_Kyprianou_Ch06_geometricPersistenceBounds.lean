-- Prove2me | Theorems.hex_df.hex_7b.Thm_Kyprianou_Ch06_geometricPersistenceBounds
-- name    : Kyprianou.Ch06.geometricPersistenceBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:44:03.604797+00:00
-- url     : https://prove2.me/theorems/df7b83d9-fc33-59f3-9ba7-20cc000045ef
-- title:
--   Geometric persistence deterministic-time bounds
-- statement:
--   Compare sign persistence at an independent geometric clock to deterministic mesh persistence by the ceiling time cutoff.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Floor
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricPersistenceBounds {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (B : Set Real) (hB : MeasurableSet B) (h d : NNReal) (hh : 0<h) (hd : 0<d) :
    let q := Real.exp (-(h:Real))
    let p := 1-q
    let g := geometricMeasure (⟨p,by dsimp [p,q]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.coe_nonneg)),by dsimp [p,q]; linarith [Real.exp_pos (-(h:Real))]⟩ : unitInterval)
    let Q := P.prod g
    let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
    let C : Set (Omega × Nat) := {z | ∀ j : Nat, 0<j → j≤z.2 → X ((j:NNReal)*h) z.1∉B}
    P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ Q C ∧
      Q C ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real))) := by
  sorry
end Kyprianou.Ch06
