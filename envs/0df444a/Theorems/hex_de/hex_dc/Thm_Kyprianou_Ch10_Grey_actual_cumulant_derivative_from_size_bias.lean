-- Prove2me | Theorems.hex_de.hex_dc.Thm_Kyprianou_Ch10_Grey_actual_cumulant_derivative_from_size_bias
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_derivative_from_size_bias
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:38:55.890142+00:00
-- url     : https://prove2.me/theorems/dedc30be-fa76-585c-8234-b21e8d49d762
-- title:
--   The positive-parameter cumulant derivative identifies the actual size-biased Laplace term
-- statement:
--   Differentiate the original population Laplace expectation and then its logarithm. The resulting derivative is the exponentially weighted first moment divided by the original Laplace value and initial mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.actual_cumulant_derivative_from_size_bias {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hk : T.killing = 0) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x t θ : Time) (hx : 0 < x) (hθ : 0 < θ) :
    let A := ∫ w, (Y.process t w).toReal *
      Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x
    HasDerivAt (fun q : ℝ => u (t : ℝ) q.toNNReal)
      (A / ((x : ℝ) * Real.exp (-(u (t : ℝ) θ * (x : ℝ))))) (θ : ℝ) := by sorry
