-- Prove2me | Theorems.hex_ee.hex_04.Thm_Kyprianou_Ch05_predictableMarkedBivariateCrossingV1
-- name    : Kyprianou.Ch05.predictableMarkedBivariateCrossingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:59:57.076432+00:00
-- url     : https://prove2.me/theorems/ee04769a-52af-4de5-a6eb-a5531a8a7e13
-- title:
--   predictableMarkedBivariateCrossingV1
-- statement:
--   The discounted marked bivariate crossing indicator is predictable in time and path.
-- source:
--   Kyprianou (2006), Exercise 5.4, equation (S.8).

import Mathlib
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.predictableMarkedBivariateCrossingV1
    {Omega : Type} [MeasurableSpace Omega] (F : Filtration NNReal inferInstance)
    (V W : NNReal → Omega → ℝ)
    (hV : Measurable[F.predictable] (Function.uncurry V))
    (hW : Measurable[F.predictable] (Function.uncurry W))
    (eta x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let psi := fun (s : ℝ) (z : ℝ × ℝ) (w : Omega) =>
      if 0 < s ∧ z.1 ∈ T ∧ V s.toNNReal w ∈ S ∧
        x - W s.toNNReal w ∈ B ∧
        W s.toNNReal w + z.2 - x ∈ A ∧
        W s.toNNReal w ≤ x ∧ x < W s.toNNReal w + z.2
      then ENNReal.ofReal (Real.exp (-eta*s)) else 0
    Measurable[F.predictable.prod inferInstance]
      (fun p : (NNReal × Omega) × (ℝ × ℝ) => psi (p.1.1 : ℝ) p.2 p.1.2) := by sorry
