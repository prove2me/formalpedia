-- Prove2me | Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable
-- name    : Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:00:41.665928+00:00
-- url     : https://prove2.me/theorems/ef7454e1-2cca-5c22-9299-2e9c31a3dff6
-- title:
--   Integrability of the bounded discounted reward at an extended stop
-- statement:
--   For a nonnegative bounded measurable reward and nonnegative discount, the genuine evaluation at a measurable extended stopping time with measurable finite observation is integrable; the infinity reward is zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- A measurable bounded nonnegative log-payoff stopped at a measurable
extended time is integrable when its finite evaluation is measurable.
The value assigned at infinity is zero. -/

theorem Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (G : ℝ → ℝ) (q x K : ℝ) (hq : 0 ≤ q)
    (hG : Measurable G) (hBound : ∀ z : ℝ, 0 ≤ G z ∧ G z ≤ K)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hX : Measurable (fun ω => X ((τ ω).untopD 0) ω)) :
    Integrable (Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τ) P := by sorry
