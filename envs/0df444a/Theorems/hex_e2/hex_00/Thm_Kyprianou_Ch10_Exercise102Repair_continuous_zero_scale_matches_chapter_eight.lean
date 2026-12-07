-- Prove2me | Theorems.hex_e2.hex_00.Thm_Kyprianou_Ch10_Exercise102Repair_continuous_zero_scale_matches_chapter_eight
-- name    : Kyprianou.Ch10.Exercise102Repair.continuous_zero_scale_matches_chapter_eight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:39:45.303825+00:00
-- url     : https://prove2.me/theorems/e200105c-b215-57a0-a723-35e5ce1fc8ab
-- title:
--   Continuous zero scale agrees with the Chapter 8 scale
-- statement:
--   The nonnegative scale transforms coincide on the positive half-line, and continuity extends equality to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Exercise102Repair.continuous_zero_scale_matches_chapter_eight
    (T : Mechanism.Parameters) (ψ V : ℝ → ℝ)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hPhi : Phi ψ 0 = 0) (hPos : ∀ θ : ℝ, 0 < θ → 0 < ψ θ)
    (hV : IsQScale ψ 0 V) (W : Time → ℝ) (hW : IsZeroScaleFunction T W)
    (hCont : Continuous W) :
    ∀ y : ℝ, 0 ≤ y → V y = W (Real.toNNReal y) := by sorry
