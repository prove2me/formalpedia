-- Prove2me | Theorems.hex_e9.hex_76.Thm_UnitaryProducts_PaperProof_Spin_spin_distance_matrix
-- name    : UnitaryProducts.PaperProof.Spin.spin_distance_matrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:42.320979+00:00
-- url     : https://prove2.me/theorems/e976da0c-811c-58a5-8e73-2e327473ad6d
-- title:
--   Spin: spin distance matrix
-- statement:
--   The inline identity of Example 5.2: the squared difference of two spin rotations is scalar.
--   This is the paper's anticommutator calculation, before taking the norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L84-L112
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L84-L112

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

theorem UnitaryProducts.PaperProof.Spin.spin_distance_matrix {d : ℕ} [NeZero d]
    {N M : Matrix (Fin d) (Fin d) ℂ}
    (hN : N.IsHermitian) (hM : M.IsHermitian)
    (hNN : N * N = 1) (hMM : M * M = 1)
    (φ : ℝ) (hNM : N * M + M * N = (2 * Real.cos φ : ℂ) • 1)
    (a b : ℝ) :
    star (evol N a - evol M b) * (evol N a - evol M b) =
      ((2 - 2 * Real.cos a * Real.cos b -
        2 * Real.sin a * Real.sin b * Real.cos φ : ℝ) : ℂ) • 1 := by sorry
