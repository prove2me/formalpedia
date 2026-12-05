-- Prove2me | Definitions.hex_a9.hex_db.Def_CapacityGap_DilationBell
-- name    : CapacityGap_DilationBell
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:12:53.953876+00:00
-- url     : https://prove2.me/theorems/a9dbd4de-c606-57ca-9784-306a624a2b70
-- title:
--   Joint Bell encoding for the mask and multiplier channels
-- statement:
--   Joint Bell encoding for the mask and multiplier channels. Conditional on the
--   public mask and multipliers the Bell-label error is uniform on a product set.
--
--   The same physical tensor channel, with its two public flags next to each other and its two quantum output indices identified with the Bell alphabet. On a retained coordinate the possible Bell errors are the negated multiples of the reported multiplier. The joint probability of the two flags and a measured Bell label x₂ conditional on the transmitted label a.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DilationBell.lean

import Definitions.hex_05.hex_e0.Def_CapacityGap_ChartPresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8f.hex_6d.Def_CapacityGap_BellDecode
import Definitions.hex_ce.hex_37.Def_CapacityGap_BellDraw
import Definitions.hex_5d.hex_c4.Def_CapacityGap_Dilation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Joint Bell encoding for the mask and multiplier channels. Conditional on the
public mask and multipliers the Bell-label error is uniform on a product set. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h



 def groupedPair (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) :=
  ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d F d)

 def jointDisplacement (U : G → unitary (Matrix d d ℂ)) (b : M) (A : F)
    (y : G) (r : R) : unitary (Matrix (d × d) (d × d) ℂ) :=
  tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word A r)))



/-- The same physical tensor channel, with its two public flags next to each
other and its two quantum output indices identified with the Bell alphabet. -/
def readoutChannel (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) (e : (d × d) ≃ G) :=
  (((Flagged.maskChannel l lo hi U).tensor (partner hh U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d F d)).reindex
      (Equiv.refl _) ((Equiv.refl (M × F)).prodCongr e)

/-- On a retained coordinate the possible Bell errors are the negated
multiples of the reported multiplier. -/
def bellErrors (hhp : h ≤ p) (A : F) (i : Fin m) : Finset (ZMod p) :=
  (symbols hhp (A i)).map (Equiv.neg (ZMod p)).toEmbedding

/-- The joint probability of the two flags and a measured Bell label x₂
conditional on the transmitted label a. -/
def readoutLaw (hhp : h ≤ p) (l : ℝ) (a : G) (x : (M × F) × G) : ℝ :=
  BellReadout.maskMass l x.1.1 * prob F x.1.2 *
    Bell.uniformOn (BellReadout.noiseSupport (bellErrors hhp x.1.2) x.1.1) (x.2-a)







end Nonadditivity.Dilation


