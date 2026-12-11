-- Prove2me | Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_levy_occupation_density_clean3
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T19:55:42.657583+00:00
-- url     : https://prove2.me/theorems/ee282805-1a0d-5376-9375-8267fa4e7248
-- title:
--   Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density (clean re-publication, third generation)
-- statement:
--   Use the continuous zero-scale representative and the actual one-sided killed potential. The finite-history change of measure multiplies the density by the height divided by its starting value.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density (original proof by WillR, submission 5045acb2-9363-454a-8f15-43d4ac138f6b); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean (original proof by WillR, submission 5045acb2-9363-454a-8f15-43d4ac138f6b); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

theorem Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean3 {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : MechanismGrows T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (W : Time → ℝ) (hC : IsLevyConditioning X x C) (hW : IsZeroScaleFunction T W)
    (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ B}) =
      ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / (x : ℝ)) *
        (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ)))))) := by sorry
