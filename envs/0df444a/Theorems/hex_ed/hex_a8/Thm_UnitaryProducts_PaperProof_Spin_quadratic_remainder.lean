-- Prove2me | Theorems.hex_ed.hex_a8.Thm_UnitaryProducts_PaperProof_Spin_quadratic_remainder
-- name    : UnitaryProducts.PaperProof.Spin.quadratic_remainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:44.591191+00:00
-- url     : https://prove2.me/theorems/eda83f72-56e4-5554-a749-275a036e0e1f
-- title:
--   Spin: quadratic remainder
-- statement:
--   A twice differentiable function with zero first derivative has a quadratic
--   remainder, obtained by applying the standard derivative and integral estimates.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinRemainders.lean#L41-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinRemainders.lean#L41-L50

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin

theorem UnitaryProducts.PaperProof.Spin.quadratic_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) (hd0 : deriv f 0 = 0) :
    (fun x : ℝ ↦ f x - f 0) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ 2) := by sorry
