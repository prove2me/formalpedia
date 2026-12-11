-- Prove2me | Theorems.hex_e0.hex_12.Thm_Mata2024_Bridges_upperExitRewardPath
-- name    : Mata2024.Bridges.upperExitRewardPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:39.764855+00:00
-- url     : https://prove2.me/theorems/e01272bb-0cf0-5ef9-90d8-18be92249eee
-- title:
--   UpperExitRewardPath
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperExitRewardPath (α C b x : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hb : 0 < b) (hx : x∈Ioc 0 b)
    (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0) (f : ℝ→ℝ) (hf : Measurable f)
    (hB : ∀ y, ‖f y‖ ≤ C) (weak : Bool)
    (hRaw : Mata2024.weakBelow (fun t (_ : Unit) => x+X t) 0 () =
      Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ())
    (G : (ℝ≥0→ℝ)→ℝ) :
    let U : ℝ≥0∞ := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let D : ℝ≥0∞ := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let s := U.toNNReal
    let V (t : ℝ≥0) := X (s+t)-X s
    let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    let Y' (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup V t-V t)
    let K : ℝ≥0∞ := if weak then weakBelow Y 0 () else strictBelow Y 0 ()
    let T : ℝ≥0∞ := if weak then weakBelow Y' 0 () else strictBelow Y' 0 ()
    let O (Z : ℝ≥0→ℝ) (A : ℝ≥0∞) := ∫ t in Ici (0:ℝ),
      if (t.toNNReal:ℝ≥0∞)<A then Real.exp (-α*t)*f (Z t.toNNReal) else 0
    (U<D → G V=O (fun t => Y' t ()) T) →
    O (fun t => Y t ()) K = O (fun t => x+X t) (min U D)+
      (if U<D then disc α U else 0)*G V := by sorry
