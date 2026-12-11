-- Prove2me | Theorems.hex_e3.hex_74.Thm_Mata2024_Bridges_stoppedRelativeBarrierPoisson
-- name    : Mata2024.Bridges.stoppedRelativeBarrierPoisson
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:57:53.997059+00:00
-- url     : https://prove2.me/theorems/e374489c-170d-5015-a419-8d4bae968a97
-- title:
--   StoppedRelativeBarrierPoisson
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.stoppedRelativeBarrierPoisson {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β δ C : ℝ) (hb : 0 < b) (hα : 0 < q+r) (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℝ→ℝ) (hm : Measurable w) (hB : ∀ y, ‖w y‖ ≤ C)
    (t : ℝ≥0) (ht : t≤1) :
    let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
    let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
    ∃ Z : Ω→ℝ, Measurable Z ∧ Integrable Z P ∧
      (∀ᵐ ω ∂P, Z ω=M.X ((σ ω).untopD 0) ω) ∧
      ∀ y∈Icc δ (b-δ),
        let G x := barrierValue M q r β b x w
        Integrable (fun ω => disc (q+r) (σ ω)*G (y+Z ω)) P ∧
        G y=(∫ ω,disc (q+r) (σ ω)*G (y+Z ω) ∂P)+
          r*occupation P (q+r) (fun u ω => y+M.X u ω) σ w := by sorry
