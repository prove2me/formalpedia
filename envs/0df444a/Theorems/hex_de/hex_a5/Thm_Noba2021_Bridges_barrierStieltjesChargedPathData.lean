-- Prove2me | Theorems.hex_de.hex_a5.Thm_Noba2021_Bridges_barrierStieltjesChargedPathData
-- name    : Noba2021.Bridges.barrierStieltjesChargedPathData
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:37:21.128859+00:00
-- url     : https://prove2.me/theorems/dea51ed9-f8bd-52bf-85ba-664baf024c2b
-- title:
--   Actual barrier Stieltjes cash is charged only at its reserve boundaries
-- statement:
--   Combine the reserve version, actual regulators, singularity, and the zero initial cash of an in-band start.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_35.hex_da.Thm_Noba2021_Bridges_barrierInitialCashWhenAlreadyInBand
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierStieltjesChargedPathData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : Eligible M b) (hx : x∈Icc 0 b) :
    let π := barrier M b x
    ∃ (Y : Ω×ℝ → ℝ) (A B : Ω → StieltjesFunction ℝ), Measurable Y ∧
      ∀ᵐ ω ∂P,
        (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
        ((A ω).measure=pathMeasure (fun t => π.L t ω)) ∧
        ((B ω).measure=pathMeasure (fun t => π.R t ω)) ∧
        (A ω).measure ⟂ₘ (B ω).measure ∧
        (∀ᵐ s ∂(A ω).measure,Y (ω,s)=b) ∧
        (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
        (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
        (∀ t, ∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) ∧
        (∀ t≥0,Y (ω,t)∈Icc 0 b) ∧ π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ Y (ω,0)=x := by sorry
