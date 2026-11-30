-- Prove2me | Theorems.hex_f8.hex_32.Thm_SYK_CLT_realPartitionFunction_single_gt_one
-- name    : SYK.CLT.realPartitionFunction_single_gt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:29.062468+00:00
-- url     : https://prove2.me/theorems/f8321d6d-f3ed-565d-a942-22358388e936
-- title:
--   CLT: real Partition Function single gt one
-- statement:
--   A single interaction already makes the finite-size partition function
--   strictly larger than its value at zero coupling.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L291-L297
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L291-L297

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.CLT.realPartitionFunction_single_gt_one [Nonempty d] (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ) (hβ : β ≠ 0)
    (s : InteractionIndex P.N P.q) :
    1 < realPartitionFunction P M β
      (WithLp.toLp 2 (Pi.single s (1 : ℝ))) := by sorry
