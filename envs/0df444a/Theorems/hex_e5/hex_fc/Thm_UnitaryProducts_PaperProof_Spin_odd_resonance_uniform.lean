-- Prove2me | Theorems.hex_e5.hex_fc.Thm_UnitaryProducts_PaperProof_Spin_odd_resonance_uniform
-- name    : UnitaryProducts.PaperProof.Spin.odd_resonance_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:26.259246+00:00
-- url     : https://prove2.me/theorems/e5fc442a-fb36-5230-8b6b-da0ca226efcf
-- title:
--   Spin: odd resonance uniform
-- statement:
--   The scaled comparison error differs from the scaled axis distance by
--   O(θ²), with one constant and one θ-neighborhood for every positive runtime.
--   This is the uniform estimate used before taking T to infinity in the paper.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L359-L393
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L359-L393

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

theorem UnitaryProducts.PaperProof.Spin.odd_resonance_uniform {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    ∃ C > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∀ T m : ℕ, 0 < T →
      (T : ℝ) * ω = (2 * m + 1) * π →
      |(T : ℝ) * ‖frameError ω θ T‖ - (T : ℝ) *
        ‖angleAxis (stepAngle ω (θ / (2 * T))) -
          angleAxis (Real.arctan (θ / (ω * T)))‖| ≤ C * θ ^ 2 := by sorry
