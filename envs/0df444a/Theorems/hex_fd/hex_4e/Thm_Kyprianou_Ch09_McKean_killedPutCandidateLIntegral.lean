-- Prove2me | Theorems.hex_fd.hex_4e.Thm_Kyprianou_Ch09_McKean_killedPutCandidateLIntegral
-- name    : Kyprianou.Ch09.McKean.killedPutCandidateLIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:54:32.498016+00:00
-- url     : https://prove2.me/theorems/fd4e88d9-1170-5672-b862-cd9b8c35b715
-- title:
--   Nonnegative integral form of the killed McKean candidate
-- statement:
--   Use the pushforward law of the independent infimum to turn the bounded nonnegative hinge into a Lebesgue integral.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- The normalized McKean candidate can be evaluated as a nonnegative
integral of the bounded hinge against a fresh sampled path and horizon
with its genuine mapped law. -/

theorem Kyprianou.Ch09.McKean.killedPutCandidateLIntegral {Ω E Y R : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace R] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (X : Ω → Y) (hX : Measurable X) (e : E → R) (he : AEMeasurable e ν)
    (J : Y × R → ℝ) (hJ : Measurable J)
    (I : Ω × E → ℝ) (hI : AEMeasurable I (P.prod ν))
    (hEq : (fun p : Ω × E => J (X p.1,e p.2)) =ᵐ[P.prod ν] I)
    (K m : ℝ) (hK : 0 < K) (hm : 0 < m) (x : ℝ) :
    ENNReal.ofReal ((∫ p, max (K*m - Real.exp (x + I p)) 0 ∂(P.prod ν)) / m) =
    ∫⁻ p : Ω × R, ENNReal.ofReal (max (K*m - Real.exp (x + J (X p.1,p.2))) 0 / m)
      ∂(P.prod (ν.map e)) := by sorry
