-- Prove2me | Theorems.hex_f0.hex_98.Thm_UnitaryProducts_PaperProof_Spin_odd_frozen_rotation
-- name    : UnitaryProducts.PaperProof.Spin.odd_frozen_rotation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:52.791932+00:00
-- url     : https://prove2.me/theorems/f098987a-9151-55d2-b425-8cf52d3815c8
-- title:
--   Spin: odd frozen rotation
-- statement:
--   Expanding the residual rotation gives the continuous factor's real axis
--   part and imaginary scalar part.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1005-L1011
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1005-L1011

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

theorem UnitaryProducts.PaperProof.Spin.odd_frozen_rotation (β ζ : ℝ) (k : ℕ) :
    evol (xz (Real.cos β) (-Real.sin β)) (π * (2 * k + 1) / 2 + ζ) =
      (-I) ^ (2 * k + 1) •
        ((Real.cos ζ : ℂ) • xz (Real.cos β) (-Real.sin β) - (I * Real.sin ζ) • 1) := by sorry
