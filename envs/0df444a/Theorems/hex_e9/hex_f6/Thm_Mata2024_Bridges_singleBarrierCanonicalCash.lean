-- Prove2me | Theorems.hex_e9.hex_f6.Thm_Mata2024_Bridges_singleBarrierCanonicalCash
-- name    : Mata2024.Bridges.singleBarrierCanonicalCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:51.209619+00:00
-- url     : https://prove2.me/theorems/e9f6347f-69e7-568e-ae10-410d2234740d
-- title:
--   Single Barrier Canonical Cash
-- statement:
--   Single Barrier Canonical Cash. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.singleBarrierCanonicalCash {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x : ℝ) (hb : Eligible M b) :
    ∀ᵐ ω ∂P,
      let Y (t : ℝ≥0) := M.X t ω
      let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
      let L (t : ℝ≥0) := if 0 < b then Lst y b (t : ℝ)
        else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0
      let R (t : ℝ≥0) := if 0 < b then Rst y b (t : ℝ)
        else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0
      Y 0 = 0 ∧ IsCadlag Y ∧ (0 < b ∨ b=0 ∧ LocallyBoundedVariationOn Y univ) ∧
        ∃ A B : StieltjesFunction ℝ, (∀ t < 0,A t = 0) ∧ (∀ t < 0,B t = 0) ∧
          (∀ t : ℝ≥0, A t = L t ∧ B t = R t) ∧
          (fun t => (barrier M b x).L t ω) = L ∧ (fun t => (barrier M b x).R t ω) = R := by sorry
