-- Prove2me | Theorems.hex_4f.hex_8d.Thm_QIT_BinaryHypothesisTest_productMarginalNussbaumSzkolaOverlap_weighted_snd_sum
-- name    : QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_snd_sum
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:12.651874+00:00
-- url     : https://prove2.me/theorems/4f8d3b7c-8ffa-569b-abc1-d90260f481cd
-- title:
--   The second marginal of the product-marginal Nussbaum--Szkola `p`
-- statement:
--   The second marginal of the product-marginal Nussbaum--Szkola `p`
--   distribution is the spectral distribution of `rhoAB.marginalB`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/BinaryHypothesisTest/Spectral.lean#L927-L1015

import Definitions.hex_a0.hex_33.Def_QIT_Information_BinaryHypothesisTest_Spectral
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Binary hypothesis test spectral API: Nussbaum-Szkola bridge

This module contains the spectral weight of a quantum state and the
Nussbaum-Szkola construction that reduces the quantum Chernoff coefficient to
its classical counterpart.  The API lives at information layer L2 because its
consumers (RenyiLimit and MutualInformationDPI) are L2, while QIT/Classical is
reserved for classical-state infrastructure.  These declarations were relocated
from QIT/HypothesisTesting/ChernoffSupport.lean as part of the L3-to-L2 layering cleanup.
-/



open QIT

universe u v



open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter Matrix Polynomial

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

open QIT
open QIT.BinaryHypothesisTest

theorem QIT.BinaryHypothesisTest.productMarginalNussbaumSzkolaOverlap_weighted_snd_sum
    (rhoAB : State (Prod a b)) (j : b) :
    ∑ x : Prod a b, ∑ i : a,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) =
      ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := by sorry
