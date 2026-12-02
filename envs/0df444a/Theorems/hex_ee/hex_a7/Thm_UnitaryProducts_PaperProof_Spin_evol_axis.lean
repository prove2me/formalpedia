-- Prove2me | Theorems.hex_ee.hex_a7.Thm_UnitaryProducts_PaperProof_Spin_evol_axis
-- name    : UnitaryProducts.PaperProof.Spin.evol_axis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:53.087433+00:00
-- url     : https://prove2.me/theorems/eea72af3-2769-5da9-91e4-5310f66d4582
-- title:
--   Spin: evol axis
-- statement:
--   Exponentiating the rotated Pauli axis commutes with the rotating frame.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L275-L282
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L275-L282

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

theorem UnitaryProducts.PaperProof.Spin.evol_axis (φ a : ℝ) :
    evol (axis φ) a = evol Z (φ / 2) * evol X a * evol Z (-(φ / 2)) := by sorry
