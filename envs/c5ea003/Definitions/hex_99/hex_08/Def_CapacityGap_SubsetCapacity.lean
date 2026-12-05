-- Prove2me | Definitions.hex_99.hex_08.Def_CapacityGap_SubsetCapacity
-- name    : CapacityGap_SubsetCapacity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:55.811964+00:00
-- url     : https://prove2.me/theorems/99083310-67d8-5ea0-8aa6-af7f5c682e06
-- title:
--   The physical flagged list channel and its all-blocklength converse
-- statement:
--   The physical flagged list channel and its all-blocklength converse.
--
--   A uniform classical flag F and an independent uniform hidden sample Y.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SubsetCapacity.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_b2.hex_77.Def_CapacityGap_ListMoment
import Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
import Definitions.hex_8e.hex_82.Def_CapacityGap_TensorFlags
import Definitions.hex_01.hex_c3.Def_Nonadditivity_BellOutput
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Definitions.hex_48.hex_2f.Def_Nonadditivity_ConjugateChannel
import Definitions.hex_96.hex_68.Def_Nonadditivity_PureChannelEntropy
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

/-! The physical flagged list channel and its all-blocklength converse. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
abbrev Flag (p h : ℕ) [NeZero p] := ↥((Finset.univ : Finset (ZMod p)).powersetCard h)

theorem flag_card (L : Flag p h) : L.val.card = h := (Finset.mem_powersetCard.mp L.property).2



abbrev Noise {ι : Type*} (L : ι → Flag p h) := (i : ι) → ↥(L i).val

theorem noise_card {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Flag p h) : Fintype.card (Noise L) = h^Fintype.card ι := by
  simp only [Noise,Fintype.card_pi,Fintype.card_coe,flag_card,Finset.prod_const,Finset.card_univ]

theorem noise_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0 < h) (L : ι → Flag p h) : Nonempty (Noise L) :=
  Fintype.card_pos_iff.mp ((noise_card L).symm ▸ pow_pos hh _)

def conditional {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0 < h) (L : ι → Flag p h)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) := by
  letI := noise_nonempty hh L
  exact KrausChannel.uniformUnitary (fun y : Noise L => U (fun i => (y i).val))












def prob (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G:ℝ)⁻¹

theorem prob_sum (G : Type*) [Fintype G] [Nonempty G] : ∑ k : G, prob G k = 1 := by
  simp [prob,Fintype.card_ne_zero]

/-- A uniform classical flag F and an independent uniform hidden sample Y. -/
def pairChannel {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    (A : F → Y → unitary (Matrix d d ℂ)) : KrausChannel d (F × d) (F × Y) :=
  Flagged.channel (prob (F × Y)) (fun _ => by dsimp [prob]; positivity) (prob_sum _) (fun k => A k.1 k.2) Prod.fst

















end Nonadditivity.SubsetCapacity


