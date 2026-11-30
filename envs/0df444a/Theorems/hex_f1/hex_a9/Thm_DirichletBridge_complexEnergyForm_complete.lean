-- Prove2me | Theorems.hex_f1.hex_a9.Thm_DirichletBridge_complexEnergyForm_complete
-- name    : DirichletBridge.complexEnergyForm_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:42:07.242955+00:00
-- url     : https://prove2.me/theorems/f1a91f99-d975-5980-a702-d1cb2e3c858e
-- title:
--   Dirichlet Bridge: complex Energy Form complete
-- statement:
--   The usual closed-form criterion on complex L². An L² limit of a
--   form-Cauchy sequence lies in the genuine complex H₀¹ graph, with convergence
--   in the two-coordinate Dirichlet energy.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7683-L7742
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7683-L7742

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
set_option maxHeartbeats 800000

theorem DirichletBridge.complexEnergyForm_complete (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ℕ → ComplexH01 Ω) (f : ComplexDomainL2 Ω)
    (huf : Filter.Tendsto (fun n => complexInclusion Ω (u n)) Filter.atTop (𝓝 f))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (complexEnergyForm Ω (u m - u n) (u m - u n)).re < ε) :
    ∃ v : ComplexH01 Ω, complexInclusion Ω v = f ∧
      Filter.Tendsto (fun n => (complexEnergyForm Ω (u n - v) (u n - v)).re)
        Filter.atTop (𝓝 0) := by sorry
