-- Prove2me | Theorems.hex_e6.hex_81.Thm_UnitaryProducts_PaperProof_Spin_precessing_spin_optimal
-- name    : UnitaryProducts.PaperProof.Spin.precessing_spin_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:28:53.333899+00:00
-- url     : https://prove2.me/theorems/e6817bd3-d259-5896-b5b7-7e5ae9706f49
-- title:
--   Spin: precessing spin optimal
-- statement:
--   Odd-resonant spins force the endpoint coefficient at every positive width.
--   The residual term contains exactly the Lipschitz and squared-derivative terms
--   from the unit-step comparison, both quadratic in the angular speed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L398-L424
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L398-L424

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.precessing_spin_optimal {w c A B : ℝ} (hw : 0 < w) (hw2 : w < 2 * π)
    (hcomparison : ∀ (ω : ℝ) (T : ℕ), 0 < ω → ω < w → 0 < T → ∀ θ : ℝ,
      (T : ℝ) * ‖frameError ω θ T‖ ≤
        c * (‖familySlope ω θ 0‖ + ‖familySlope ω θ 1‖) +
        A * (ω * θ ^ 2 / 2) + B * unitSupNorm (familySlope ω θ) ^ 2) :
    1 / (2 * w * Real.sin (w / 2)) - 1 / w ^ 2 ≤ c := by sorry
