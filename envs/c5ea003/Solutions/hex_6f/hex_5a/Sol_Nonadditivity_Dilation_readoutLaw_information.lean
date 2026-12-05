-- Prove2me | solution 1 for Nonadditivity.Dilation.readoutLaw_information
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:14:36.017408+00:00
-- url     : https://prove2.me/submissions/90f92090-a14e-4e1a-afcc-542edd1f10e7

import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_3b.hex_22.Def_CapacityGap_NonadditiveReadout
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
import Theorems.hex_d5.hex_a4.Thm_Nonadditivity_Bell_flaggedRate

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
namespace Nonadditivity.Bell

open Finset







theorem entropy_uniform {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : entropy (uniformOn S) = Real.log S.card := by
  classical
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold entropy uniformOn
  simp only [apply_ite Real.log, ite_mul, mul_ite, mul_zero, zero_mul,
    Real.log_inv, Real.log_zero]
  simp [hn]

/-- A uniform input flattens every additive displacement law, even for a fixed flag. -/
theorem additiveUniformOutput {G : Type*} [Fintype G] [AddCommGroup G]
    (noise : G → ℝ) (hn : ∑ y, noise y = 1) (y : G) :
    (∑ x, (Fintype.card G : ℝ)⁻¹ * noise (y-x)) = (Fintype.card G : ℝ)⁻¹ := by
  rw [← Finset.mul_sum]
  have he := (Equiv.subLeft y).sum_comp noise
  change (∑ x, noise (y-x)) = ∑ x, noise x at he
  rw [he, hn, mul_one]







end Nonadditivity.Bell

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# Tensor products of actual quantum density matrices

This file constructs the Kronecker product of two PSD trace-one complex
matrices and proves von Neumann entropy additivity. No entropy law or
eigenvalue formula is postulated: the proof uses unitary diagonalization,
characteristic-polynomial root multisets, and the logarithm product identity.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section






















/-! ## Rectangular Gram matrices and pure-state reductions -/













end

end Nonadditivity.Entropy

/-! The flagged Bell measurement for the actual mask and dilation
channels and its exact one-use classical mutual information in bits. -/

noncomputable section
namespace Nonadditivity.Dilation

open Entropy Channels Finset
open scoped Matrix Classical







private theorem split_entropy {F G : Type*} [Fintype F] [Fintype G]
    (q : F → ℝ) (r : F → G → ℝ) (hr : ∀ f, ∑ y, r f y = 1) :
    shannon (fun x : F × G => q x.1 * r x.1 x.2) = shannon q + ∑ f, q f * shannon (r f) := by
  simp only [shannon, Fintype.sum_prod_type, mul_log_mul, sum_add_distrib,
    ← mul_sum, hr, mul_one, mul_neg, sum_neg_distrib, neg_add_rev]
  ac_rfl

private theorem additive_info {F G : Type*} [Fintype F] [Fintype G] [AddCommGroup G]
    (q : F → ℝ) (r : F → G → ℝ) (hq : ∑ f, q f = 1) (hr : ∀ f, ∑ y, r f y = 1) :
    uniformInformationBits (fun a (x : F × G) => q x.1 * r x.1 (x.2-a)) =
      (Real.log (Fintype.card G) - ∑ f, q f * shannon (r f)) / Real.log 2 := by
  let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have count : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have norm : ∑ _ : G, w = 1 := by simp [w, count]
  have output (x : F × G) : (∑ a, w * (q x.1 * r x.1 (x.2-a))) = q x.1 * w := by
    simp_rw [mul_left_comm w (q x.1)]
    rw [← mul_sum, Bell.additiveUniformOutput _ (hr x.1)]
  have shift (a : G) (f : F) : ∑ y, r f (y-a) = 1 := by
    simpa only [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-a)) (r f)).trans (hr f)
  have conditional (a : G) : shannon (fun x : F × G => q x.1 * r x.1 (x.2-a)) =
      shannon q + ∑ f, q f * shannon (r f) := by
    rw [split_entropy q (fun f y => r f (y-a)) (shift a)]
    congr 1
    apply sum_congr rfl
    intro f _
    congr 1
    unfold shannon
    apply congrArg Neg.neg
    simpa only [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-a)) (fun y => r f y * Real.log (r f y))
  have uniform : shannon (fun _ : G => w) = Real.log (Fintype.card G) := by
    simp [shannon, w, Real.log_inv, count]
  change (shannon (fun x : F × G => ∑ a, w * (q x.1 * r x.1 (x.2-a))) -
    ∑ a, w * shannon (fun x : F × G => q x.1 * r x.1 (x.2-a))) / _ = _
  simp_rw [output, conditional]
  rw [split_entropy q (fun _ _ => w) (fun _ => norm)]
  simp_rw [uniform]
  rw [← sum_mul, hq, one_mul, ← sum_mul, norm, one_mul]
  ring

variable {p h m : ℕ} [Fact p.Prime]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ



variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (X : CoreTensor.Representation B d)



end Nonadditivity.Dilation

end

/-! The flagged Bell measurement for the actual mask and dilation
channels and its exact one-use classical mutual information in bits. -/


open Nonadditivity
open Nonadditivity.Dilation

open Entropy Channels Finset
open scoped Matrix Classical











variable {p h m : ℕ} [Fact p.Prime]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ

theorem solution (hh : 0 < h) (hhp : h ≤ p) (l : ℝ) :
    uniformInformationBits (readoutLaw (m := m) hhp l) = (m : ℝ) * l * Real.log ((p : ℝ)/h) / Real.log 2 := by
  let q (x : M × F) := BellReadout.maskMass l x.1 * SubsetCapacity.prob F x.2
  let r (x : M × F) := Bell.uniformOn (BellReadout.noiseSupport (bellErrors hhp x.2) x.1)
  have maskSum : ∑ b : M, BellReadout.maskMass l b = 1 := by
    unfold BellReadout.maskMass
    rw [← Fintype.prod_sum (fun (_ : Fin m) (bit : Bool) => if bit then l else 1-l)]
    simp
  have hq : ∑ x, q x = 1 := by simp only [q, Fintype.sum_prod_type, ← mul_sum, SubsetCapacity.prob_sum, mul_one, maskSum]
  have support (x : M × F) : (BellReadout.noiseSupport (bellErrors hhp x.2) x.1).Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro i
    split
    · apply card_pos.mp
      simpa [bellErrors] using hh
    · exact univ_nonempty
  have hr (x) : ∑ y, r x y = 1 := Bell.uniform_sums_one _ (support x)
  change uniformInformationBits (fun a (x : (M × F) × G) => q x.1 * r x.1 (x.2-a)) = _
  rw [additive_info q r hq hr]
  congr 1
  have cardG : (Fintype.card G : ℝ) = (p : ℝ)^m := by simp
  rw [cardG]
  calc
    _ = ∑ x : M × F, q x * (Real.log ((p : ℝ)^m) - shannon (r x)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul]
    _ = ∑ A : F, SubsetCapacity.prob F A * ∑ b : M, BellReadout.maskMass l b *
        (Real.log ((p : ℝ)^m) - shannon (r (b,A))) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [q, mul_sum, mul_left_comm, mul_assoc]
    _ = _ := by
      have each (A : F) : (∑ b : M, BellReadout.maskMass l b *
          (Real.log ((p : ℝ)^m) - shannon (r (b,A)))) = (m : ℝ)*l*Real.log ((p : ℝ)/h) := by
        have H (b : M) : shannon (r (b,A)) = Real.log ((BellReadout.noiseSupport (bellErrors hhp A) b).card : ℝ) :=
          Bell.entropy_uniform _ (support (b,A))
        simp_rw [H]
        exact Bell.flaggedRate hh l (bellErrors hhp A) (fun i => by simp [bellErrors])
      simp_rw [each]
      rw [← sum_mul, SubsetCapacity.prob_sum, one_mul]
