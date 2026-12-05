-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:58.144458+00:00
-- url     : https://prove2.me/submissions/b6276d1e-a19e-4e6a-8873-7f037f0f7836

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
import Theorems.hex_d8.hex_0b.Thm_QIT_MatrixMap_ofKraus_conjugated_apply
import Theorems.hex_87.hex_c9.Thm_QIT_cMatrixPosDefComplexPower_ofReal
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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement



















































/-- Real-axis specialization of the complex rotated Kraus family. -/
theorem sandwichedRenyiRotatedKrausComplex_ofReal
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (s : ℝ) :
    sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ) =
      fun k => CFC.rpow τ.matrix s * K k * CFC.rpow σ.matrix (-s) := by
  funext k
  have hneg : -((s : ℂ)) = ((-s : ℝ) : ℂ) := by norm_num
  unfold sandwichedRenyiRotatedKrausComplex
  rw [cMatrixPosDefComplexPower_ofReal hτ s]
  rw [hneg, cMatrixPosDefComplexPower_ofReal hσ (-s)]

































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness













































































































































































end State

end

end QIT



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

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (s : ℝ)
    (X : CMatrix a) :
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K (s : ℂ) X =
      MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ)) X := by
  let T : CMatrix b := CFC.rpow τ.matrix s
  let S : CMatrix a := CFC.rpow σ.matrix (-s)
  have hTstar : star T = T := by
    have hTpsd : T.PosSemidef := by
      simpa [T] using cMatrix_rpow_posSemidef (A := τ.matrix) (s := s) hτ.posSemidef
    exact hTpsd.isHermitian.eq
  have hSstar : star S = S := by
    have hSpsd : S.PosSemidef := by
      simpa [S] using cMatrix_rpow_posSemidef (A := σ.matrix) (s := -s) hσ.posSemidef
    exact hSpsd.isHermitian.eq
  have hneg : -((s : ℂ)) = ((-s : ℝ) : ℂ) := by norm_num
  have hconj :
      MatrixMap.ofKraus (fun k => T * K k * S) X =
        T * MatrixMap.ofKraus K (S * X * S) * T := by
    simpa [hSstar, hTstar, Matrix.mul_assoc] using
      (MatrixMap.ofKraus_conjugated_apply K T S X)
  have hfamily :
      (fun k => T * K k * S) =
        sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ) := by
    funext k
    simp [T, S, sandwichedRenyiRotatedKrausComplex_ofReal]
  calc
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K (s : ℂ) X =
        T * MatrixMap.ofKraus K (S * X * S) * T := by
          change cMatrixPosDefComplexPower τ.matrix hτ (s : ℂ) *
              MatrixMap.ofKraus K
                (cMatrixPosDefComplexPower σ.matrix hσ (-((s : ℂ))) * X *
                  cMatrixPosDefComplexPower σ.matrix hσ (-((s : ℂ)))) *
                cMatrixPosDefComplexPower τ.matrix hτ (s : ℂ) =
              T * MatrixMap.ofKraus K (S * X * S) * T
          rw [cMatrixPosDefComplexPower_ofReal hτ s]
          rw [hneg, cMatrixPosDefComplexPower_ofReal hσ (-s)]
    _ = MatrixMap.ofKraus (fun k => T * K k * S) X := hconj.symm
    _ = MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ)) X := by
          rw [hfamily]
