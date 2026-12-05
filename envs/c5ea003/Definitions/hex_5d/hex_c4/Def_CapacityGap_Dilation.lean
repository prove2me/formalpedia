-- Prove2me | Definitions.hex_5d.hex_c4.Def_CapacityGap_Dilation
-- name    : CapacityGap_Dilation
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:12:30.801742+00:00
-- url     : https://prove2.me/theorems/5dc4cdef-f38b-5de8-a551-1ad1e735a139
-- title:
--   The multiplier flags and the finite Kraus channel of the Nonadditive construction
-- statement:
--   The multiplier flags and the finite Kraus channel of the Nonadditive construction.
--
--   Each hidden index selects one of the first \(h\) multiples of its public multiplier, starting with zero. The dilation channel samples its multiplier and its hidden interval index independently at each site. Only the multipliers appear in the output. Distinct interval indices produce distinct field elements when \(h\le p\).
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Dilation.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_99.hex_08.Def_CapacityGap_SubsetCapacity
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

/-! The multiplier flags and the finite Kraus channel of the Nonadditive construction. -/

noncomputable section
namespace Nonadditivity.Dilation

open Channels
open scoped Matrix

variable {p h : ℕ} [Fact p.Prime]

/-- Each hidden index selects one of the first \(h\) multiples of its public
multiplier, starting with zero. -/
def word {ι : Type*} (A : ι → (ZMod p)ˣ) (r : ι → Fin h) : ι → ZMod p :=
  fun i => (A i : ZMod p) * ((r i).val : ZMod p)

/-- The dilation channel samples its multiplier and its hidden interval
index independently at each site. Only the multipliers appear in the output. -/
def partner {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    [Nonempty d] (hh : 0 < h) (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → (ZMod p)ˣ) × d) ((ι → (ZMod p)ˣ) × (ι → Fin h)) := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact SubsetCapacity.pairChannel (fun A r => BellOutput.conjugateUnitary (U (word A r)))

/-- Distinct interval indices produce distinct field elements when \(h\le p\). -/
def symbolEmbedding (hhp : h ≤ p) (a : (ZMod p)ˣ) : Fin h ↪ ZMod p where
  toFun i := (a : ZMod p) * (i.val : ZMod p)
  inj' := by
    intro i j eq
    have hc : (i.val : ZMod p) = (j.val : ZMod p) := mul_left_cancel₀ a.ne_zero eq
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hhp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hhp)] using congrArg ZMod.val hc

/-- The support of the hidden symbol reported by a multiplier flag. -/
def symbols (hhp : h ≤ p) (a : (ZMod p)ˣ) : Finset (ZMod p) :=
  Finset.univ.map (symbolEmbedding hhp a)

@[simp] theorem card_symbols (hhp : h ≤ p) (a : (ZMod p)ˣ) :
    (symbols hhp a).card = h := by simp [symbols]

def symbolEquiv (hhp : h ≤ p) (a : (ZMod p)ˣ) : Fin h ≃ ↥(symbols hhp a) :=
  Equiv.ofBijective
    (fun i => ⟨symbolEmbedding hhp a i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => (symbolEmbedding hhp a).injective (congrArg Subtype.val eq),
      fun ⟨_, mem⟩ => by
        obtain ⟨i, _, eq⟩ := Finset.mem_map.mp mem
        exact ⟨i, Subtype.ext eq⟩⟩

@[simp] theorem symbolEquiv_val (hhp : h ≤ p) (a : (ZMod p)ˣ) (i : Fin h) :
    (symbolEquiv hhp a i).val = (a : ZMod p) * (i.val : ZMod p) := rfl

/-- Conditional Fourier coefficient at one site of the dilation channel. -/
def coefficient (h : ℕ) (a : (ZMod p)ˣ) (v : ZMod p) : ℂ :=
  (∑ r : Fin h, ZMod.stdAddChar (v * ((a : ZMod p) * (r.val : ZMod p)))) / (h : ℂ)

end Nonadditivity.Dilation


