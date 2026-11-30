-- Prove2me | Theorems.hex_f3.hex_7e.Thm_Kyprianou_Ch06_Bridges_strictGridJointEpochHeightLimitV2
-- name    : Kyprianou.Ch06.Bridges.strictGridJointEpochHeightLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:23:15.090573+00:00
-- url     : https://prove2.me/theorems/f37e8224-6cbe-523c-a146-37be0ad557a9
-- title:
--   Joint strict-grid epoch-height and endpoint convergence
-- statement:
--   The strict grid endpoint converges from the left, so left continuity makes the endpoint height converge. Right approximations to earlier times give convergence of the grid maximum, and the unique completed maximum theorem yields the joint epoch-height limit for any maximizing tie convention.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- At a positive horizon continuous from the left, arbitrary choices of
maximising grid indices converge jointly in epoch and height when the
completed maximum epoch is unique. The endpoint itself converges as well. -/
theorem Kyprianou.Ch06.Bridges.strictGridJointEpochHeightLimitV2 (f : NNReal → Real) (e g : NNReal) (he : 0 < e)
    (d : Nat → NNReal) (hd : ∀ n, 0 < d n) (hdl : Tendsto d atTop (𝓝 0))
    (G : Nat → Nat)
    (hG : ∀ n, G n ≤ Nat.ceil ((e : Real)/(d n : Real))-1)
    (hmax : ∀ n k : Nat, k ≤ Nat.ceil ((e : Real)/(d n : Real))-1 →
      f ((k : NNReal)*d n) ≤ f ((G n : NNReal)*d n))
    (hbounded : BddAbove (f '' Icc 0 e))
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ContinuousWithinAt f (Iio e) e)
    (hunique : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real) - (r : Real)| < eps ∧ sSup (f '' Icc 0 e) - eps < f v) → r = g) :
    let N := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
    Tendsto (fun n => ((G n : NNReal)*d n, f ((G n : NNReal)*d n))) atTop
      (𝓝 (g, sSup (f '' Icc 0 e))) ∧
    Tendsto (fun n => ((N n : NNReal)*d n, f ((N n : NNReal)*d n))) atTop
      (𝓝 (e,f e)) := by
  sorry
