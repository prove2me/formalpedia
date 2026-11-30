-- Prove2me | Theorems.hex_e0.hex_4b.Thm_BddSupp_logPot_laplacian
-- name    : BddSupp.logPot_laplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:31.701421+00:00
-- url     : https://prove2.me/theorems/e04b44cf-814d-5fd8-8713-41a3d407380d
-- title:
--   Bdd Supp: log Pot laplacian
-- statement:
--   **Local `C²` regularity and Poisson equation for the logarithmic potential.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5976-L6104
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5976-L6104

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem BddSupp.logPot_laplacian {f : ℂ → ℝ} {M ρ : ℝ} (hf : BddSupp f M ρ) {W : Set ℂ}
    (hW : IsOpen W) (hfW : ContDiffOn ℝ 1 f W) {w₀ : ℂ} (hw₀ : w₀ ∈ W) :
    ContDiffAt ℝ 2 (logPot f) w₀ ∧ Laplacian.laplacian (logPot f) w₀ = 2 * π * f w₀ := by sorry
