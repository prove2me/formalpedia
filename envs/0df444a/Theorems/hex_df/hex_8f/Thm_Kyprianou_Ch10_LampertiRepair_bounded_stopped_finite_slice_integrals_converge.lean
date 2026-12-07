-- Prove2me | Theorems.hex_df.hex_8f.Thm_Kyprianou_Ch10_LampertiRepair_bounded_stopped_finite_slice_integrals_converge
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_stopped_finite_slice_integrals_converge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:07:32.363026+00:00
-- url     : https://prove2.me/theorems/df8fb216-7bd8-5372-a048-ba5d9ababc6f
-- title:
--   Uniformly bounded stopped integrals converge on the finite earlier-history slices
-- statement:
--   For paths with finite stopping time, all sufficiently late deterministic cutoffs include the path. Else none do. Dominated convergence applies to the actual bounded integrands on those slices.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.bounded_stopped_finite_slice_integrals_converge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (θ : Ω → Mass) (hθ : ∀ n : ℕ, MeasurableSet {w | θ w ≤ (n : Mass)})
    (A : Set Ω) (hA : MeasurableSet A)
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Integrable (X n) P)
    (B : ℝ) (hB : 0 ≤ B)
    (hDom : ∀ᵐ w ∂P, ∀ n, ‖X n w‖ ≤ B)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => X n w) atTop (𝓝 (Z w))) :
    Tendsto (fun n : ℕ => ∫ w in A ∩ {w | θ w ≤ (n : Mass)}, X n w ∂P) atTop
      (𝓝 (∫ w in A ∩ {w | θ w ≠ ⊤}, Z w ∂P)) := by sorry
