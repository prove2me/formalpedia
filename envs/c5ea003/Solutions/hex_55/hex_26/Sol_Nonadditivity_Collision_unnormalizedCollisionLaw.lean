-- Prove2me | solution 1 for Nonadditivity.Collision.unnormalizedCollisionLaw
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:14:24.607777+00:00
-- url     : https://prove2.me/submissions/132d8d6e-3023-4693-aa51-cef7b6e9484a

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_76.hex_96.Thm_Nonadditivity_Collision_erase_sum
import Theorems.hex_d6.hex_a6.Thm_Nonadditivity_Collision_twirl_square

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]



































end Nonadditivity.AdjointPurity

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



private theorem twirl_square_re {G : Type*} [Fintype G] [AddCommGroup G] (u : G → unitary (Matrix d d ℂ))
      (X : Matrix d d ℂ)
      (ha : ∀ y z X, translate u y (translate u z X) = translate u (y+z) X) :
      let b := (KrausChannel.uniformUnitary u).map X
      (b*b).trace.re = ∑ y, (Fintype.card G : ℝ)⁻¹ * (X * translate u y X).trace.re := by
    have hc := congrArg Complex.re (twirl_square u ha X)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, ← Finset.mul_sum] using hc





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

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/


open Nonadditivity
open Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]











variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem solution (U : V → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (X : Matrix d d ℂ) (hX : X.PosSemidef) :
    ∃ μ : V → ℝ, (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = (let b := (KrausChannel.uniformUnitary U).map X; (b*b).trace.re) ∧
      ∀ A : Finset (Fin m),
        let b := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
        (b*b).trace.re = (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then μ y else 0 := by
  classical
  let μ (y : V) : ℝ := (Fintype.card V : ℝ)⁻¹ * (X * translate U y X).trace.re
  have hμ (y : V) : 0 ≤ μ y := by
    dsimp only [μ]
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hUy : (translate U y X).PosSemidef :=
      hX.mul_mul_conjTranspose_same (U y : Matrix d d ℂ)
    have ht := AdjointPurity.trace_mul_nonneg (A := X) (B := translate U y X) hX hUy
    exact (Complex.nonneg_iff.mp ht).1
  have H := twirl_square_re U X (translate_add U hmul)
  refine ⟨μ,hμ,H.symm,?_⟩
  intro A
  let b := fun i => decide (i ∈ A)
  let U' := fun y => U (MaskAction.erase b y)
  have hadd (y z : V) : MaskAction.erase b (y+z) = MaskAction.erase b y + MaskAction.erase b z := by
    ext i
    cases hb : b i <;> simp [MaskAction.erase,hb]
  have ha (y z : V) (M : Matrix d d ℂ) : translate U' y (translate U' z M) = translate U' (y+z) M := by
    exact (translate_add U hmul _ _ _).trans (congrArg (fun x => translate U x M) (hadd y z).symm)
  exact (twirl_square_re U' X ha).trans (erase_sum A μ)
