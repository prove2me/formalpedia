-- Prove2me | Theorems.hex_ff.hex_4e.Thm_Nonadditivity_FlagEntropy_mask_holevo
-- name    : Nonadditivity.FlagEntropy.mask_holevo
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:40:03.18365+00:00
-- url     : https://prove2.me/theorems/ff4e7fd7-c5ac-5770-b1d0-4e00634e2661
-- title:
--   Mask holevo (Flag Entropy)
-- statement:
--   A uniform upper bound on the mean conditional-output entropy deficit of every input also bounds the Holevo information of the flagged mask channel.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/FlagEntropy.lean#L62-L87

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_3f.hex_7c.Def_CapacityGap_QITState
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_01.hex_31.Def_QIT_Information_Entropy_EntropyTensorPower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Entropy and Holevo bounds for the actual reported mask, including the
classical flag entropy, which cancels between signals and their average. -/

open Nonadditivity
open Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]





variable {p m : ℕ} [NeZero p]

theorem Nonadditivity.FlagEntropy.mask_holevo [Nonempty d] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (R : ℝ)
    (h : ∀ ρ : DensityMatrix d, (∑ b, Tilt.maskMass r b * (Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) ≤ R) :
    (Flagged.maskChannel r hr0 hr1 U).holevo ≤ R := by sorry
