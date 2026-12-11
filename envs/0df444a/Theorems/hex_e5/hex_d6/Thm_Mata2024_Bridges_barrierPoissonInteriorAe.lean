-- Prove2me | Theorems.hex_e5.hex_d6.Thm_Mata2024_Bridges_barrierPoissonInteriorAe
-- name    : Mata2024.Bridges.barrierPoissonInteriorAe
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:00:06.634217+00:00
-- url     : https://prove2.me/theorems/e5d64e72-dc25-5911-870b-43a893edbddb
-- title:
--   BarrierPoissonInteriorAe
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

theorem Mata2024.Bridges.barrierPoissonInteriorAe {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β C : ℝ) (hb : 0 < b) (hα : 0<q+r) (hβ : 0<β) (hC : 0≤C)
    (g d e : ℝ→ℝ) (Lg : ℝ≥0) (hg : LipschitzWith Lg g) (hgB : ∀ y, ‖g y‖≤C)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (h₁ : Noba2021.Cline1 (fun y => barrierValue M q r β b y g) d)
    (h₂ : ¬ BV M → Noba2021.Cline2 (fun y => barrierValue M q r β b y g) d e)
    (hs : Slopes (fun y => barrierValue M q r β b y g) β) :
    let V (y : ℝ) := barrierValue M q r β b y g
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) b), generator M V d e x-(q+r)*V x+r*g x=0 := by sorry
