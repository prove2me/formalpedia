-- Prove2me | Theorems.hex_ed.hex_5a.Thm_SYK_CLT_realPartitionFunction_moments
-- name    : SYK.CLT.realPartitionFunction_moments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:32.277573+00:00
-- url     : https://prove2.me/theorems/ed5ab17d-a4aa-568c-8c30-8be7c7f71ba2
-- title:
--   CLT: real Partition Function moments
-- statement:
--   Finite Gaussian models have the moments needed for these centerings.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L349-L407
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L349-L407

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

theorem SYK.CLT.realPartitionFunction_moments [Nonempty d] (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ) :
    MemLp (realPartitionFunction P M β) 2 (standardGaussianMeasure P.N P.q) ∧
      Integrable (fun g ↦ Real.log (realPartitionFunction P M β g))
        (standardGaussianMeasure P.N P.q) ∧
      0 < (∫ g, realPartitionFunction P M β g ∂standardGaussianMeasure P.N P.q) := by sorry
