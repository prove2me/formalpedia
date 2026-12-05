-- Prove2me | Theorems.hex_01.hex_47.Thm_Nonadditivity_DeterministicCatalogue_sharp_catalogue_charge
-- name    : Nonadditivity.DeterministicCatalogue.sharp_catalogue_charge
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:14:50.473902+00:00
-- url     : https://prove2.me/theorems/0147bf5b-4dac-5cdf-a53d-5c92c438b9e2
-- title:
--   Subtracting the separately optimized rates from the Bell rate leaves
-- statement:
--   Subtracting the separately optimized rates from the Bell rate leaves
--   at least half the homogeneous shortfall at every specified block width.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueSharpCharges.lean#L9-L51

import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Absorb the norm errors and all exceptional input dimensions in the
same finite bound. The good and exceptional site counts partition the input. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

theorem Nonadditivity.DeterministicCatalogue.sharp_catalogue_charge {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (width : 2*sharpHalfWidth p ≤ b) {m E R good rate : ℝ}
    (hm : 0 ≤ m) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (fraction : E ≤ (9/Real.sqrt b)*m)
    (passing : good ≤ (m-E)*(R + 2*(4*QIT.log2 p/Real.sqrt b)-sharpShortfall p))
    (allSites : rate ≤ good+2*E*QIT.log2 p) :
    rate+m*sharpShortfall p/2 ≤ m*R := by sorry
