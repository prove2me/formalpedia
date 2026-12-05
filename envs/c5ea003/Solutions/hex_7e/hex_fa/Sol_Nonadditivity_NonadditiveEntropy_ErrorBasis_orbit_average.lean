-- Prove2me | solution 1 for Nonadditivity.NonadditiveEntropy.ErrorBasis.orbit_average
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:33.543319+00:00
-- url     : https://prove2.me/submissions/bb73e347-8f56-4eea-9947-fedcec3e9186

import Definitions.hex_be.hex_82.Def_CapacityGap_NonadditiveEntropyOrbit
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Analysis.Convex.Jensen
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
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! The Holevo quantity and minimum output entropy of a channel covariant
under a complete orthogonal family of input unitaries. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]



namespace ErrorBasis

omit [Nonempty G] in
private theorem rows (B : ErrorBasis d G) (i j k l : d) :
    ∑ a, (B.U a : Matrix d d ℂ) i k * star ((B.U a : Matrix d d ℂ) j l) =
      if i = j ∧ k = l then (Fintype.card d : ℂ) else 0 := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  let D := BellColumns.decoder W B.orth B.index
  let c := Real.sqrt (1 / (Fintype.card d : ℝ))
  have scalar : (c : ℂ) * (c : ℂ) = ((Fintype.card d : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have eq := congrArg (fun X : Matrix G G ℂ => X (B.index (i,k)) (B.index (j,l)))
    (Unitary.coe_mul_star_self D)
  change (∑ a, (D : Matrix G G ℂ) (B.index (i,k)) a *
    star ((D : Matrix G G ℂ) (B.index (j,l)) a)) = _ at eq
  simp only [D, BellColumns.decoder, Matrix.of_apply, Equiv.symm_apply_apply, BellColumns.amplitude,
    Pi.smul_apply, Flagged.bellAmplitude, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at eq
  have term (a : G) : ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ)) =
      ((Fintype.card d : ℂ))⁻¹ * (W a i k * conj (W a j l)) := by rw [← scalar]; ring
  change (∑ a, ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ))) = _ at eq
  simp_rw [term] at eq
  rw [← Finset.mul_sum] at eq
  have nonzero : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [← mul_assoc, nonzero, mul_ite] using congrArg ((Fintype.card d : ℂ) * ·) eq







end ErrorBasis

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]







end Nonadditivity.NonadditiveEntropy

end

/-! The Holevo quantity and minimum output entropy of a channel covariant
under a complete orthogonal family of input unitaries. -/


open Nonadditivity
open Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]



open Nonadditivity
open Nonadditivity.NonadditiveEntropy
open Nonadditivity.NonadditiveEntropy.ErrorBasis

theorem solution (B : ErrorBasis d G) (ρ : DensityMatrix d) :
    DensityMatrix.mixture (fun _ : G => 1 / (Fintype.card G : ℝ)) (fun _ => by positivity)
      (by simp [Fintype.card_ne_zero]) (fun a => ρ.unitaryConjugate (B.U a)) = maximallyMixed d := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  have sum (i j : d) :
      (∑ a, (W a * ρ.matrix * (W a)ᴴ) i j) =
        if i = j then (Fintype.card d : ℂ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    calc
      _ = ∑ l, ∑ k, ρ.matrix k l * (∑ a, W a i k * star (W a j l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        simp_rw [show ∀ i j k l, (∑ a, W a i k * star (W a j l)) = _ from B.rows]
        by_cases h : i = j
        · simp only [h, true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ← Finset.sum_mul]
          rw [show (∑ i, ρ.matrix i i) = 1 from ρ.normalized, one_mul]
        · simp [h]
  have card : (Fintype.card G : ℂ) = (Fintype.card d : ℂ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod, pow_two] using (Fintype.card_congr B.index).symm :
      Fintype.card G = Fintype.card d ^ 2)
  apply DensityMatrix.ext
  ext i j : 1
  change (∑ a, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
      (W a * ρ.matrix * (W a)ᴴ)) i j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum, maximallyMixed,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Matrix.one_apply, card]
  split_ifs <;> simp [Fintype.card_ne_zero, pow_two]
