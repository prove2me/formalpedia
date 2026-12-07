-- Prove2me | Theorems.hex_e4.hex_ee.Thm_Kyprianou_Ch10_LampertiRepair_actual_splice_mean_compensation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_splice_mean_compensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:58:02.222768+00:00
-- url     : https://prove2.me/theorems/e4eed45d-9e2a-537f-b169-cb300e48c86a
-- title:
--   The genuine killed-copy average agrees with the original normalized compensation
-- statement:
--   On zero termination use the real killed-copy exponential mean; on actual killing keep the cemetery. Fubini gives exactly the original stopped population compensation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_splice_mean_compensation {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ) (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hT : HasKilledLaplaceExponent X ζ T) (q : Time)
    (K : ℝ → ℝ) (L : Mass) (zeroEnd : Bool) (a : Time)
    (hK : ∀ s t, IntervalIntegrable K volume s t)
    (hfreeze : L ≠ ⊤ → ∀ t ≥ L.toReal, K t = if zeroEnd then 1 else 0)
    (H : ℝ × ξ → ℝ)
    (hH : ∀ t ≥ 0, ∀ z, H (t,z) =
      if L ≠ ⊤ ∧ zeroEnd = true ∧ L.toReal < t then
        let d := Real.toNNReal (t - L.toReal)
        if (d : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path d z)) else 0
      else K t)
    (ha : Integrable (fun z => H (a,z)) (X.law 0))
    (hJ : Integrable H ((volume.restrict (Ioc 0 (a : ℝ))).prod (X.law 0))) :
    (∫ z, H (a,z) - Mechanism.psi T q * (∫ t in (0:ℝ)..(a : ℝ), H (t,z)) ∂X.law 0) =
      K a - Mechanism.psi T q * (∫ t in (0:ℝ)..(min (a : Mass) L).toReal, K t) := by sorry
