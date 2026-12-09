-- Prove2me | Theorems.hex_ff.hex_8d.Thm_Noba2021_Bridges_finiteVerificationFromEventualGrid
-- name    : Noba2021.Bridges.finiteVerificationFromEventualGrid
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:18:39.293532+00:00
-- url     : https://prove2.me/theorems/ff8d2708-6b43-5147-ba34-83c8d1c53a32
-- title:
--   Finite verification from eventually valid fine-grid inequalities
-- statement:
--   Apply the finite cash ledger along the eventual tail of sufficiently fine meshes, then take the cash limit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_91.Thm_Noba2021_Bridges_finiteGridPolicyLedger
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteVerificationFromEventualGrid {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (T : ℝ≥0) (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n)
    (hErr : Tendsto (fun n : ℕ => ((n:ℝ)+1)*E n) atTop (𝓝 0))
    (hStep : ∀ᶠ n : ℕ in atTop, ∀ y ≥ 0,
      (∫ ω, w (y+M.X (T/((n:ℝ≥0)+1)) ω) ∂P) ≤
        Real.exp (q*((T:ℝ)/((n:ℝ)+1)))*(w y+E n)) :
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      (V π.L).toReal-β*(V π.R).toReal + Real.exp (-q*(T:ℝ))*w 0 ≤ w x := by sorry
