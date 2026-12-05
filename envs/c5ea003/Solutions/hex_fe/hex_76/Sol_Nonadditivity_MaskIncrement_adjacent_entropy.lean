-- Prove2me | solution 1 for Nonadditivity.MaskIncrement.adjacent_entropy
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:10.362176+00:00
-- url     : https://prove2.me/submissions/3bae4ad3-ec44-4db0-a597-bf439c777255

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_9b.hex_c9.Thm_Nonadditivity_MaskIncrement_entropy_of_erase
import Theorems.hex_96.hex_da.Thm_Nonadditivity_MaskIntersection_compose

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/

noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]







/-- Scalar phases cancel in conjugation by a projective representation. -/
theorem translate_add {G : Type*} [Add G] (U : G → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (y z : G) (X : Matrix d d ℂ) : translate U y (translate U z X) = translate U (y+z) X := by
  obtain ⟨c,hc,hm⟩ := hmul y z
  have eq : translate U y (translate U z X) =
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ)) * X *
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ))ᴴ := by
    simp only [translate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [eq,hm]
  simp [translate, Matrix.conjTranspose_smul, smul_smul, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, hc]



variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p









end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {m : ℕ} {Y : Type*} [Fintype Y]





end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder

section MatrixSprinkling
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
open Channels




end MatrixSprinkling

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator



















end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {d : Type*} [Fintype d]









end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]

/-- Every member of a projective group fixes its twirl by conjugation. -/
theorem conjugate_average (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) (y : G) :
    translate U y ((KrausChannel.uniformUnitary U).map X) =
      (KrausChannel.uniformUnitary U).map X := by
  classical
  let t : ℂ := ((Fintype.card G : ℝ)⁻¹:ℝ)
  have av : (KrausChannel.uniformUnitary U).map X = t • ∑ z, translate U z X := by
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, t, translate, Finset.smul_sum]
  rw [av]
  have eq : translate U y (t • ∑ z, translate U z X) = t • ∑ z, translate U y (translate U z X) := by
    simp only [translate,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  rw [eq]
  simp_rw [hact]
  exact congrArg (t • ·) (Equiv.sum_comp (Equiv.addLeft y) (fun z => translate U z X))





variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p






end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator





variable {d : Type*} [Fintype d] [DecidableEq d]


















end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator













end Nonadditivity.Collision

end

/-! Umegaki relative entropy of nested erasures is their actual difference
of von Neumann entropies. All logs are evaluated spectrally with log 0 = 0. -/

open Nonadditivity
open Nonadditivity.MaskIncrement
open Entropy Channels Affinity
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution [Nonempty d] {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let s := fun (r : Bool) => (MaskAction.conditionalChannel (Function.update b i r) U).output ρ
    relativeEntropy (s true) (s false) = (s false).vonNeumann - (s true).vonNeumann := by
  let e (k : Fin m) := decide (k ≠ i)
  let u (y : Fin m → ZMod p) := U (MaskAction.erase e y)
  let s (r : Bool) := (MaskAction.conditionalChannel (Function.update b i r) U).output ρ
  have comp : (fun k => e k && Function.update b i true k) = Function.update b i false := by
    funext k
    by_cases h : k = i
    · subst k; simp [e]
    · simp [e,h,Function.update_of_ne]
  have hd := MaskIntersection.compose U W hcard horth hconj e (Function.update b i true) ρ
  rw [comp] at hd
  have hm : (KrausChannel.uniformUnitary u).map (s true).matrix = (s false).matrix :=
    congrArg DensityMatrix.matrix hd
  apply entropy_of_erase u _ _ hm
  intro y
  rw [← hm]
  apply Collision.conjugate_average u
  intro x z X
  change Collision.translate U _ (Collision.translate U _ _) = Collision.translate U _ _
  rw [Collision.translate_add U hmul]
  congr 1
  funext k
  cases h : e k <;> simp [MaskAction.erase,h]
