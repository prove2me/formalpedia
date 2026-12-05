-- Prove2me | Theorems.hex_db.hex_6a.Thm_QIT_State_sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
-- name    : QIT.State.sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:35:05.812546+00:00
-- url     : https://prove2.me/theorems/db6a5abf-782c-56db-ac2e-e6d5758c0edd
-- title:
--   Beigi right-boundary factorization for the source-faithful weighted map
-- statement:
--   Beigi right-boundary factorization for the source-faithful weighted map.
--
--   On the line `Re z = -1/2`, the analytic map
--   `X ↦ τ^z Φ(σ^{-z} X σ^{-z}) τ^z` factors as imaginary unitary rotations of
--   the real `z = -1/2` unital Kraus endpoint.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/HighAlpha.lean#L1481-L1587

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement























































































































open scoped Matrix.Norms.L2Operator

theorem QIT.State.sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (z : ℂ) (X : CMatrix a) :
    let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
    let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
    let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X =
      Uτ *
        MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) *
        Uτ := by sorry
