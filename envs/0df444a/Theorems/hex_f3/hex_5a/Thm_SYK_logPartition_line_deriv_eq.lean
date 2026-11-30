-- Prove2me | Theorems.hex_f3.hex_5a.Thm_SYK_logPartition_line_deriv_eq
-- name    : SYK.logPartition_line_deriv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:24.423793+00:00
-- url     : https://prove2.me/theorems/f35ae06f-e0b4-5eb3-9da7-8e5a61bdce86
-- title:
--   SYK: log Partition line deriv eq
-- statement:
--   The directional derivative of `logPartition` along `V`, expressed as a
--   thermal expectation of the (normalized) SYK energy.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L249-L262
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L249-L262

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration

theorem SYK.logPartition_line_deriv_eq
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (J V : CouplingSpace P.N P.q) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ logPartition P β M (J + r • V))
      (-(β : ℝ) * (expectation
        (thermalDensity β
          (normalizedHamiltonian P M (J + s • V)))
        (normalizedHamiltonian P M V)).re) s := by sorry
