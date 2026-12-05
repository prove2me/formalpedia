-- Prove2me | Definitions.hex_fb.hex_5a.Def_CapacityGap_NonadditiveRealization
-- name    : CapacityGap_NonadditiveRealization
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:13:22.569766+00:00
-- url     : https://prove2.me/theorems/fb5afdc1-6c3d-50a7-a048-5ee0e1d14ebd
-- title:
--   Physical input bases and the Bell rate for a nonsingular form of any
-- statement:
--   Physical input bases and the Bell rate for a nonsingular form of any
--   even size. The coordinate pairing fixes the displacement for each noise label.
--
--   Transport the Weyl representation to the specified finite input basis. The dual-labeled noise displacements form an orthogonal error basis.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveRealization.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a9.hex_db.Def_CapacityGap_DilationBell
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

/-! Physical input bases and the Bell rate for a nonsingular form of any
even size. The coordinate pairing fixes the displacement for each noise label. -/

noncomputable section
namespace Nonadditivity.Dilation
open CoreTensor Channels
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))

/-- Transport the Weyl representation to the specified finite input basis. -/
theorem finite_representation (J : RandomForm.UpperPairs (Fin m) → ZMod p)
    (two : (2 : ZMod p) ≠ 0) (regular : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) :
    Nonempty (Representation (ChartCore.matrix J).toBilin' D) := by
  classical
  obtain ⟨R, dim, W, zero, mul, adj, tr⟩ := PhysicalWeyl.exists_for_form J two regular
  let e : R ≃ D := Fintype.equivFinOfCardEq dim
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  refine ⟨⟨fun v => E (W v), ?_, ?_, ?_, ?_⟩⟩
  · change E (W 0) = 1
    rw [zero, map_one]
  · intro v w
    rw [← map_mul, mul, map_smul, PhysicalWeyl.alternating_eq]
  · intro v
    change E (W (-v)) = (E (W v))ᴴ
    rw [adj]
    rfl
  · intro v
    rw [Matrix.trace_map, tr, Fintype.card_congr e]

theorem word_card (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    Fintype.card (Fin m → ZMod p) = Fintype.card (Fin (p^(m/2))) * Fintype.card (Fin (p^(m/2))) := by
  obtain ⟨k, hk⟩ := hm
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  congr 1
  omega

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (two : (2 : ZMod p) ≠ 0) (X : Representation B d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)

omit [Nonempty d] in
/-- The dual-labeled noise displacements form an orthogonal error basis. -/
theorem displacement_orthogonal (a b : V) :
    ((DualMask.displacement B ha hn X a : Matrix d d ℂ)ᴴ * DualMask.displacement B ha hn X b).trace =
      if a=b then (Fintype.card d : ℂ) else 0 := by
  let v := DualMask.dual B hn
  change ((X.W (-v a))ᴴ * X.W (-v b)).trace = _
  rw [WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace]
  simp only [neg_inj, v.injective.eq_iff, eq_comm]



end Nonadditivity.Dilation


