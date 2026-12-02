-- Prove2me | Theorems.hex_ed.hex_59.Thm_UnitaryProducts_PaperProof_Spin_xz_spectrum
-- name    : UnitaryProducts.PaperProof.Spin.xz_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:07.261192+00:00
-- url     : https://prove2.me/theorems/ed5926d9-76c6-5f6a-addc-43c320f47dcf
-- title:
--   Spin: xz spectrum
-- statement:
--   The continuous rotating-frame generator has eigenvalues equal to the
--   positive and negative length of its Pauli coefficient vector.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L460-L468
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L460-L468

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

theorem UnitaryProducts.PaperProof.Spin.xz_spectrum (a b : ℝ) :
    spectrum ℂ (xz a b) =
      {((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ), -((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ)} := by sorry
