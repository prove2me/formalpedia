-- Prove2me | Definitions.hex_dd.hex_9b.Def_CapacityGap_DeterministicChannelsPartition
-- name    : CapacityGap_DeterministicChannelsPartition
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:14:51.556489+00:00
-- url     : https://prove2.me/theorems/dd9bf875-9643-5573-8c23-21b883c1ba0d
-- title:
--   Splitting the deterministic product into good and exceptional factors for
-- statement:
--   Splitting the deterministic product into good and exceptional factors for
--   analysis. The order and membership of the original catalogue are arbitrary.
--
--   A simultaneous relabeling of the input, output, and environment bases.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicChannelsPartition.lean

import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8f.hex_34.Def_CapacityGap_DeterministicChannels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! Splitting the deterministic product into good and exceptional factors for
analysis. The order and membership of the original catalogue are arbitrary. -/
noncomputable section
namespace Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy
variable {ι ο κ η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ] [Fintype η]
private theorem holevo_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevo = S.holevo := by
  have ho : T.output = S.output := by
    funext ρ
    apply DensityMatrix.ext
    exact h ρ.matrix
  unfold holevo outputs
  rw [ho]
private theorem holevoBits_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevoBits = S.holevoBits := by
  rw [holevoBits, T.holevo_eq_of_map_eq S h]; rfl
end Nonadditivity.Channels.KrausChannel

namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

/-- A simultaneous relabeling of the input, output, and environment bases. -/
structure Relabel (T S : FiniteQuantumChannel) where
  i : T.Input ≃ S.Input
  o : T.Output ≃ S.Output
  k : T.Environment ≃ S.Environment
  entries : ∀ u a b, T.channel.kraus u a b = S.channel.kraus (k u) (o a) (i b)

namespace Relabel

 def refl (T : FiniteQuantumChannel) : Relabel T T :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩

 def trans {A B C : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel B C) :
    Relabel A C :=
  ⟨e.i.trans f.i, e.o.trans f.o, e.k.trans f.k,
    fun u a b => (e.entries u a b).trans (f.entries _ _ _)⟩

 def prod {A B C D : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel C D) :
    Relabel (tensorChannel A C) (tensorChannel B D) where
  i := e.i.prodCongr f.i
  o := e.o.prodCongr f.o
  k := e.k.prodCongr f.k
  entries u a b := congrArg₂ (· * ·) (e.entries u.1 a.1 b.1) (f.entries u.2 a.2 b.2)









theorem chi_eq {T S : FiniteQuantumChannel} (e : Relabel T S) : T.chi = S.chi := by
  change T.channel.holevoBits = S.channel.holevoBits
  rw [← KrausChannel.holevoBits_reindex T.channel e.i e.o]
  apply KrausChannel.holevoBits_eq_of_map_eq
  intro X
  symm
  apply KrausChannel.map_eq_of_kraus_equiv _ _ e.k
  intro u
  ext a b
  exact (e.entries (e.k.symm u) (e.o.symm a) (e.i.symm b) |>.trans
    (by simp)).symm

 def power {T S : FiniteQuantumChannel} (e : Relabel T S) :
    (n : ℕ) → Relabel (blockChannel T n) (blockChannel S n)
  | 0 => e
  | n + 1 => (power e n).prod e

 theorem normalized_eq {T S : FiniteQuantumChannel} (e : Relabel T S) (n : ℕ) :
    normalizedPowerHolevo T.channel n = normalizedPowerHolevo S.channel n :=
  congrArg (fun z : ℝ => z / ((n+1 : ℕ) : ℝ)) ((e.power n).chi_eq)

 theorem capacity_eq {T S : FiniteQuantumChannel} (e : Relabel T S) :
    T.regularizedHolevo = S.regularizedHolevo := by
  unfold FiniteQuantumChannel.regularizedHolevo
  rw [show normalizedPowerHolevo T.channel = normalizedPowerHolevo S.channel from
    funext e.normalized_eq]

end Relabel





end Nonadditivity.DeterministicCatalogue


