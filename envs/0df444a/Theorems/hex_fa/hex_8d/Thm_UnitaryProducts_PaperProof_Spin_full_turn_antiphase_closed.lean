-- Prove2me | Theorems.hex_fa.hex_8d.Thm_UnitaryProducts_PaperProof_Spin_full_turn_antiphase_closed
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_antiphase_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:37.497994+00:00
-- url     : https://prove2.me/theorems/fa8d61fe-19f0-594b-ad15-0815d76edd4f
-- title:
--   Spin: full turn antiphase closed
-- statement:
--   The continuous endpoint and rounded product become opposite at θ=2π.
--   The norm of their sum is exactly the residual already shown to vanish.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L26-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L26-L45

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Complex Real Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.PaperProof.Spin

theorem UnitaryProducts.PaperProof.Spin.full_turn_antiphase_closed :
    Tendsto (fun T : ℕ ↦
      evol Z ((2 * π) / 2) * evol (((2 * π * T : ℝ) • X) - (2 * π) • Z) (1 / 2) +
      evol (family (2 * π) (2 * π) 1) (1 / 2) *
        (unitProduct (family (2 * π) (2 * π)) T).1 *
        evol (family (2 * π) (2 * π) 0) (-(1 / 2))) atTop (𝓝 0) := by sorry
