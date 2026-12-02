-- Prove2me | Theorems.hex_ef.hex_16.Thm_UnitaryProducts_PaperProof_Spin_continuous_phase_uniform
-- name    : UnitaryProducts.PaperProof.Spin.continuous_phase_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:13.434475+00:00
-- url     : https://prove2.me/theorems/ef16285b-2c69-55df-8d85-eb44537b708b
-- title:
--   Spin: continuous phase uniform
-- statement:
--   The continuous phase ρ differs from ωT/2 by O(θ²/T), with an explicit
--   bound valid for every precession angle and positive runtime.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L246-L256
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L246-L256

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

theorem UnitaryProducts.PaperProof.Spin.continuous_phase_uniform {ω : ℝ} (hω : 0 < ω) (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) * |Real.sqrt (ω ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - ω * T / 2| ≤
      θ ^ 2 / (2 * ω) := by sorry
