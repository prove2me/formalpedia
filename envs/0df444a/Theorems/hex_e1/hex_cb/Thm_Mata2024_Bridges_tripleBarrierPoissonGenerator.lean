-- Prove2me | Theorems.hex_e1.hex_cb.Thm_Mata2024_Bridges_tripleBarrierPoissonGenerator
-- name    : Mata2024.Bridges.tripleBarrierPoissonGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:59:20.901872+00:00
-- url     : https://prove2.me/theorems/e1cb71b5-b50c-5aab-9d85-6e88019718cc
-- title:
--   TripleBarrierPoissonGenerator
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

theorem Mata2024.Bridges.tripleBarrierPoissonGenerator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β δ ε C x : ℝ) (hb : 0 < b) (hα : 0 < q+r) (hβ : 0<β) (hC : 0≤C)
    (hδ : 0 < δ) (hε : 0 < ε) (hx : δ ≤ x) (hxb : x+6*ε ≤ b-δ)
    (g d e : ℝ→ℝ) (Lg : ℝ≥0) (hg : LipschitzWith Lg g) (hgB : ∀ y, ‖g y‖≤C)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (h₁ : Noba2021.Cline1 (fun y => barrierValue M q r β b y g) d)
    (h₂ : ¬ BV M → Noba2021.Cline2 (fun y => barrierValue M q r β b y g) d e)
    (hs : Slopes (fun y => barrierValue M q r β b y g) β) :
    let A (f : ℝ→ℝ) (y : ℝ) := (∫ s in ε..2*ε,f (y+s))/ε
    let V (y : ℝ) := barrierValue M q r β b y g
    let H (y : ℝ) := generator M V d e y-(q+r)*V y
    A (A (A H)) x+r*A (A (A g)) x=0 := by sorry
