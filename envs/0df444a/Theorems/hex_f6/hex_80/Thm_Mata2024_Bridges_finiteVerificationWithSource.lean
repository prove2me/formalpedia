-- Prove2me | Theorems.hex_f6.hex_80.Thm_Mata2024_Bridges_finiteVerificationWithSource
-- name    : Mata2024.Bridges.finiteVerificationWithSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:09.810383+00:00
-- url     : https://prove2.me/theorems/f680fba6-eb70-5b59-9c5c-85bfbc718ef1
-- title:
--   Finite-horizon ledger with running reward and uniform error
-- statement:
--   Let the mesh go to zero in the finite-grid cash inequality, using the convergent expected reward sum and the uniform generator error.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteVerificationWithSource {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β)
    (π : Policy Ω) (hπ : Admissible M q x π)
    (f : ℝ → ℝ) (hf : Slopes f β) (T : ℝ≥0) (e p : ℝ → ℝ)
    (he : ∀ t, 0 ≤ e t) (hErr : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0))
    (hStep : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ y ≥ 0,
      (∫ ω, f (y+M.X t ω) ∂P)-f y ≤ (t:ℝ)*(q*f y-p y+e t))
    (hp : ∀ s, Integrable (fun ω => p (reserve M x π s ω)) P) (B : ℝ)
    (hPay : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
      Real.exp (-q*(k:ℝ)*((T:ℝ)/((n:ℝ)+1)))*((T:ℝ)/((n:ℝ)+1))*
        (∫ ω,p (reserve M x π ((k:ℝ≥0)*(T/((n:ℝ≥0)+1))) ω) ∂P))
      atTop (𝓝 B)) :
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧ (V π.L).toReal-β*(V π.R).toReal+
      Real.exp (-q*(T:ℝ))*f 0+B ≤ f x := by sorry
