-- Prove2me | Theorems.hex_ef.hex_83.Thm_SYK_thermalDensity_isDensityMatrix
-- name    : SYK.thermalDensity_isDensityMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:21.099278+00:00
-- url     : https://prove2.me/theorems/ef83aa4b-6bf1-5b06-afba-0320d7e37a60
-- title:
--   SYK: thermal Density is Density Matrix
-- statement:
--   The SYK construction uses the thermal Density is Density Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L311-L324
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L311-L324

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.thermalDensity_isDensityMatrix [Nonempty d] (β : NNReal)
    {H : Matrix d d ℂ} (hH : star H = H) :
    IsDensityMatrix (thermalDensity β H) := by sorry
