-- Prove2me | Theorems.hex_dc.hex_6f.Thm_Kyprianou_Ch06_Bridges_jointCharacteristicRootSumLawV2
-- name    : Kyprianou.Ch06.Bridges.jointCharacteristicRootSumLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:19:47.88156+00:00
-- url     : https://prove2.me/theorems/dc6fc128-2629-5196-9a30-db77c140e3a4
-- title:
--   Joint characteristic convolution roots determine the actual finite sum law
-- statement:
--   Identify the joint characteristic transform of the pushforward of the finite iid sum using the finite product integral, then apply bivariate Fourier uniqueness. This exposes the exact sum-law equality needed to transfer half-line support to the convolution roots.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.jointCharacteristicRootSumLawV2 (mu nu : Measure (NNReal × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] (n : Nat)
    (hroot : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
      (∫ z, Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂nu)^n) :
    mu = (Measure.pi (fun _ : Fin n => nu)).map
      (fun x => ((∑ i, (x i).1), (∑ i, (x i).2))) := by
  sorry
