-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.wide_passing_mask_rate
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:48.339066+00:00
-- url     : https://prove2.me/submissions/2b4861e2-2f79-41d7-af2c-baa4882cc884

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_c1.hex_73.Def_CapacityGap_CatalogueCurrentFrame
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Theorems.hex_80.hex_f0.Thm_Nonadditivity_DeterministicCatalogue_ordered_mask_rate
import Theorems.hex_99.hex_5d.Thm_Nonadditivity_DeterministicCatalogue_sharp_product_moment
import Theorems.hex_1c.hex_0e.Thm_Nonadditivity_DeterministicCatalogue_wide_width_scale
import Theorems.hex_42.hex_4a.Thm_Nonadditivity_DeterministicEntropy_Physical_wide_mask_deficit

namespace Nonadditivity.SMFiniteCompletion
end Nonadditivity.SMFiniteCompletion

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! Core frames for the exact Weyl realizations of the 336 catalogue.
The row-query estimate separately receives the sharp list bound on the
regular query blocks and arbitrary conditional row laws. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset LocalChart DeterministicFrequency

variable {p : ℕ} [Fact p.Prime]





theorem current_frame_mean (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) :
    MaskDerivative.mean (NonadditiveMeanCore.added (currentFrame a two q ok).C) q.l ≤ Real.sqrt a.size :=
  (Nonadditivity.DeterministicCatalogue.currentCore a two q ok).choose_spec.2.2



end Nonadditivity.DeterministicCatalogue

end

/-! Physical Weyl realization for a direct sum of different commutation forms. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open DeterministicEntropy.Geometry CoreTensor BlockCoordinates Finset
open scoped Matrix
variable {p n m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]
local notation "V" => Fin m → ZMod p



theorem many_dual (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (y : Fin (n*m) → ZMod p) :
    Nonadditivity.BlockCoordinates.blocks n m (DualMask.dual (DeterministicEntropy.Geometry.form B)
      (DeterministicEntropy.Geometry.nondegenerate B ha hn) y) =
      fun j => DualMask.dual (B j) (hn j) (Nonadditivity.BlockCoordinates.blocks n m y j) := by
  let M := DeterministicEntropy.Geometry.form B
  let nondeg := DeterministicEntropy.Geometry.nondegenerate B ha hn
  let v := fun j => DualMask.dual (B j) (hn j) (Nonadditivity.BlockCoordinates.blocks n m y j)
  suffices DualMask.dual M nondeg y = (Nonadditivity.BlockCoordinates.blocks n m).symm v by
    rw [this, LinearEquiv.apply_symm_apply]
  apply (M.toDual nondeg).injective
  apply LinearMap.ext
  intro z
  change M (DualMask.dual M nondeg y) z = M ((Nonadditivity.BlockCoordinates.blocks n m).symm v) z
  rw [DualMask.pairing, SprinklingChart.dot_blocks, DeterministicEntropy.Geometry.form_apply,
    LinearEquiv.apply_symm_apply]
  exact Finset.sum_congr rfl (fun j _ => (DualMask.pairing _ _ _ _).symm)

/-- The product representation's dual displacement is exactly the physical
tensor of the block displacements, including their phases. -/
theorem many_displacement_eq [Nonempty d]
    (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (X : ∀ j, Representation (B j) d)
    (y : Fin (n*m) → ZMod p) :
    (DualMask.displacement (DeterministicEntropy.Geometry.form B)
      (DeterministicEntropy.Geometry.alt B ha) (DeterministicEntropy.Geometry.nondegenerate B ha hn)
      (manyRepresentation B X) y : Matrix _ _ ℂ) =
      Moment.blockTensor (fun j => (DualMask.displacement (B j) (ha j) (hn j) (X j)
        (Nonadditivity.BlockCoordinates.blocks n m y j) : Matrix d d ℂ)) := by
  change Moment.blockTensor _ = _
  dsimp only [manyRepresentation, DualMask.displacement]
  rw [map_neg, many_dual B ha hn]
  rfl

/-- The same physical system can be passed to the heterogeneous entropy trial
or directly to the tensor-product Kraus converse. Both its test basis and
its noise unitaries agree, including the dual noise coordinates. -/
theorem many_system_eq [Nonempty d]
    (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (X : ∀ j, Representation (B j) d)
    (two : (2:ZMod p) ≠ 0) (hd : Fintype.card V = Fintype.card d * Fintype.card d) :
    SprinklingChart.system (DeterministicEntropy.Geometry.form B) (DeterministicEntropy.Geometry.alt B ha)
      (DeterministicEntropy.Geometry.nondegenerate B ha hn) two (manyRepresentation B X)
      (cardinality n hd) =
    productSystem (fun j => SprinklingChart.system (B j) (ha j) (hn j) two (X j) hd) := by
  have same {S T : PhysicalSprinkling.System p (n*m) (Fin n → d)}
      (unitaries : S.U = T.U) (weyls : S.W = T.W) : S = T := by
    cases S; cases T; congr
  apply same
  rotate_left
  · rfl
  funext y
  apply Subtype.ext
  exact many_displacement_eq B ha hn X y

end Nonadditivity.DeterministicCatalogue

end

/-! Apply the heterogeneous deficit to every positive blocklength of the mask product. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open PhysicalSprinkling DeterministicFrequency ActualConsequences Channels RegularizedHolevo Entropy
open scoped ComplexOrder Matrix
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1400000 in
theorem solution {h n : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) (large : 2*sharpHalfWidth p ≤ 2*h) (hn : 0<n)
    (A : Fin n → Form (ZMod p) (2*h)) (pass : ∀ j, CurrentPasses q.u q.l (upper p (A j))) (r : ℕ) :
    let xs := List.ofFn fun j => (⟨h,A j⟩ : WeylBlock p)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct xs two q.l lo hi).channel r ≤
      ((n*(2*h):ℕ):ℝ) * (q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 + 4*QIT.log2 p/Real.sqrt (2*h) - sharpShortfall p) := by
  intro xs lo hi
  let b := 2*h
  let D := Fin (p^(b/2))
  let a (j : Fin n) := (⟨h,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b D := (a j).system two
  let η := 4*Real.log p/Real.sqrt (b:ℝ)
  let R := q.l*q.theta - Real.log (1+q.k*q.u^2)/2 + η - Real.log 2*sharpShortfall p
  have raw := ordered_mask_rate S q.l lo hi r R
  have fact : maskProduct xs two q.l lo hi = channelProduct
      (List.ofFn (fun j => (a j).mask two q.l lo hi)) := by
    simp [maskProduct,xs,a,Function.comp_def]
  rw [fact]
  apply le_trans (raw ?_)
  · change ((n*b:ℕ):ℝ) * R / Real.log 2 ≤ _
    apply le_of_eq
    dsimp only [R,η,b]
    rw [q.k_eq,q.theta_eq,q.root_eq]
    unfold QIT.log2
    push_cast
    field_simp [(Real.log_pos one_lt_two).ne']
  · intro ρ _
    let N := (r+1)*n
    let piece (j : Fin N) := a (finProdFinEquiv.symm j).2
    let J (j : Fin N) : RandomForm.UpperPairs (Fin b) → ZMod p := upper p (piece j).form
    let sharp (j : Fin N) : CurrentPasses q.u q.l (J j) := pass _
    let F (j : Fin N) : LocalChart.RecoveryFrame p b := currentFrame (piece j) two q (sharp j)
    let B (j : Fin N) : LinearMap.BilinForm (ZMod p) (Fin b → ZMod p) := (ChartCore.matrix (J j)).toBilin'
    let X (j : Fin N) : CoreTensor.Representation (B j) D := (piece j).weyl two
    let Y := manyRepresentation (n:=N) (m:=b) (d:=D) B X
    have hd := Dilation.word_card p b (even_two_mul h)
    have hb : 0 < b := (by decide : 0<400).trans_le (wide_width_scale big large).2.2
    have hη : 0 ≤ η := div_nonneg (by linarith only [big]) (Real.sqrt_nonneg _)
    have hraw := DeterministicEntropy.Physical.wide_mask_deficit F two Y (BlockCoordinates.cardinality N hd)
      q (by rwa [q.L_eq]) hb (Nat.mul_pos (Nat.succ_pos _) hn) large ρ η hη
      (fun j => current_frame_mean (piece j) two q (sharp j)) (fun j => (sharp j).2.2)
      (sharp_product_moment J X two q hb (fun j => (sharp j).1) ρ)
    have he := many_system_eq (n:=N) (m:=b) (d:=D) B (fun j => ChartCore.matrix_isAlt (J j) two)
      (fun j => (piece j).nondegenerate) X two hd
    let value (T : System p (N*b) (Fin N → D)) := MaskDerivative.mean (deficit T ρ) q.l
    exact (congrArg value he.symm).le.trans hraw
