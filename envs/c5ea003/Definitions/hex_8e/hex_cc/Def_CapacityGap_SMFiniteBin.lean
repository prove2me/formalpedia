-- Prove2me | Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
-- name    : CapacityGap_SMFiniteBin
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:12.928051+00:00
-- url     : https://prove2.me/theorems/8ecc04d5-8ab2-586f-9430-5a060b9b513a
-- title:
--   Finite single-coordinate tests on the original mask, in bits
-- statement:
--   Finite single-coordinate tests on the original mask, in bits.
--
--   Probability of a spectral pair staying in the same bin, averaged over a uniform offset. Distances and the width are measured in bits.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteBin.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
import Definitions.hex_ae.hex_3e.Def_CapacityGap_SMFiniteBinOffset
import Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

namespace Nonadditivity.MeanAcceptance
end Nonadditivity.MeanAcceptance

/-! Finite single-coordinate tests on the original mask, in bits. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]





/-- Probability of a spectral pair staying in the same bin, averaged over
a uniform offset. Distances and the width are measured in bits. -/
def matchProb (a b : DensityMatrix d) (K ω : ℝ) : ℝ :=
  ∑ r, pairMass a b r * max (1 - |mismatch a b K r| / ω) 0











end Nonadditivity.SMFiniteBin


