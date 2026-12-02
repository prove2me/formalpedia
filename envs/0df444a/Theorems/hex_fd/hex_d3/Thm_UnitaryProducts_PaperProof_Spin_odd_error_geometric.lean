-- Prove2me | Theorems.hex_fd.hex_d3.Thm_UnitaryProducts_PaperProof_Spin_odd_error_geometric
-- name    : UnitaryProducts.PaperProof.Spin.odd_error_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:02.897335+00:00
-- url     : https://prove2.me/theorems/fdd3cb36-73d7-5f6d-9b65-4c3b309ff89b
-- title:
--   Spin: odd error geometric
-- statement:
--   The three-line norm calculation in Example 5.2(i): first expose the
--   powered axes, then remove their common unit phase and expand the residual
--   rotation, and finally take the square root of the adjoint square.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1040-L1080
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1040-L1080

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.odd_error_geometric (θ : ℝ) (k : ℕ) :
    let T : ℕ := 2 * k + 1
    let ζ := Real.sqrt (π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T / 2
    let α := θ / (2 * T)
    let β := Real.arctan (θ / (π * T))
    let A := xz (Real.cos α) (-Real.sin α) -
      (Real.cos ζ : ℂ) • xz (Real.cos β) (-Real.sin β)
    ‖frameError π θ T‖ = ‖A + (I * Real.sin ζ) • 1‖ ∧
      ‖frameError π θ T‖ = Real.sqrt (‖A‖ ^ 2 + Real.sin ζ ^ 2) := by sorry
