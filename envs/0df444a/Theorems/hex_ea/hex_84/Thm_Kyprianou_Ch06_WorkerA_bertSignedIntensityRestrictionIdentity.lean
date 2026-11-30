-- Prove2me | Theorems.hex_ea.hex_84.Thm_Kyprianou_Ch06_WorkerA_bertSignedIntensityRestrictionIdentity
-- name    : Kyprianou.Ch06.WorkerA.bertSignedIntensityRestrictionIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:24:49.226565+00:00
-- url     : https://prove2.me/theorems/ea84676c-bb4a-59cc-9221-8c9929a17a8f
-- title:
--   Exact signed finite-region restriction identity
-- statement:
--   The sum of a positive and reflected negative restriction with positive cutoffs equals restriction of the original measure to the corresponding two signed regions.
-- source:
--   Maller (2018), signed finite compound Poisson approximation of the bounded variation regularity criterion.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedIntensityRestrictionIdentity (nu : Measure Real) (e d : Real) (he : 0 < e) (hd : 0 < d)
    (t : ENNReal) :
    ((t • nu.restrict (Ioi (0 : Real))).restrict (Ici e)) +
      (((t • (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)).restrict (Ici d)).map
        (fun x : Real => -x)) =
      t • nu.restrict (Ici e ∪ Iic (-d)) := by
  sorry
