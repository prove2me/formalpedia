-- Prove2me | Theorems.hex_74.hex_90.Thm_Nonadditivity_CommonForm_ambient_nullity_le
-- name    : Nonadditivity.CommonForm.ambient_nullity_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:09.998694+00:00
-- url     : https://prove2.me/theorems/7490557b-1aed-53ac-9709-cfd40318cf2e
-- title:
--   Restricting a supported radical vector to the mask gives an injection into the
-- statement:
--   Restricting a supported radical vector to the mask gives an injection into the
--   radical of the principal submatrix.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CommonForm.lean#L54-L88

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
import Definitions.hex_fe.hex_20.Def_CapacityGap_PhysicalWeyl
import Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Definitions.hex_de.hex_96.Def_CapacityGap_UniformRadial
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One choice of form satisfying the finite all-mask and all-use estimates. -/

open Nonadditivity
open Finset RandomForm
open scoped Classical Matrix ComplexOrder

theorem Nonadditivity.CommonForm.ambient_nullity_le {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (J : UpperPairs ι → K) (s : Finset ι) :
    Module.finrank K (CoreCompletion.radical (ChartCore.matrix J).toBilin'
      (CoreCompletion.maskSpan (Pi.basisFun K ι) s)) ≤
      Module.finrank K (PrincipalMinor.restrictedRad J s) := by sorry
