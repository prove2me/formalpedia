-- Prove2me | Theorems.hex_e8.hex_07.Thm_minmax_upper
-- name    : minmax_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:26:39.033988+00:00
-- url     : https://prove2.me/theorems/e807eabc-5a61-578c-af9e-f3d988aecbc4
-- title:
--   minmax upper: minmax upper
-- statement:
--   **Upper bound** for the weighted min–max values.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L911-L1026
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L911-L1026

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem minmax_upper (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    (hmax : ∀ i < m, ∀ x, (∀ l < i, ⟪e l, x⟫_ℝ = 0) →
      ⟪greenOp hw.meas hw.bound x, x⟫_ℝ ≤ μ i * ‖x‖ ^ 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j ≤
      ENNReal.ofReal (1 / μ (j - 1)) := by sorry
