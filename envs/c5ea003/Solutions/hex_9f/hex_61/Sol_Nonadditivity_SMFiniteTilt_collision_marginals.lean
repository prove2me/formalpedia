-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.collision_marginals
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:00.946959+00:00
-- url     : https://prove2.me/submissions/4bb2fdc0-970d-453f-bef2-8d7b39b69789

import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Theorems.hex_14.hex_4d.Thm_Nonadditivity_Collision_bin_filter_map
import Theorems.hex_76.hex_96.Thm_Nonadditivity_Collision_erase_sum
import Theorems.hex_d6.hex_a6.Thm_Nonadditivity_Collision_twirl_square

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

/-! Normalization and single-coordinate marginals of the collision law.
All inverses below use the positive support of the reference state. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {m p : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p



variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

theorem solution (U : V → unitary Mat)
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat)*(U z : Mat) = c • (U (y+z) : Mat))
    (ρ : Mat) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ))) :
    let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ):ℂ))
    let μ (y : V) := (Fintype.card V : ℝ)⁻¹ * (ρ * Z * translate U y ρ * Z).trace.re
    (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j=0 then μ y else 0) =
      relativeSquare b ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ)/p := by
  classical
  intro Z μ
  let f (u : ℝ) := (Real.sqrt (Real.sqrt u))⁻¹
  let F := Matrix.diagonal (fun i => (f (b i) : ℂ))
  let X := F*ρ*F
  have hF : F*F = Z := by
    rw [show F*F = Matrix.diagonal (fun i => (f (b i):ℂ)*(f (b i):ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    funext i
    rw [←Complex.ofReal_mul, ←sq]
    simp only [f,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have filtered (y : V) : translate U y X = F*translate U y ρ*F := by
    have h := bin_filter_map U (translate_add U hm) ρ b href f (fun _ : Unit => y) ρ
    simpa [X,F,translate,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map] using h
  have weight (y : V) : (Fintype.card V : ℝ)⁻¹ * (X*translate U y X).trace.re = μ y := by
    dsimp only [μ]
    rw [filtered]
    have rot : (X*(F*translate U y ρ*F)).trace = (ρ*Z*translate U y ρ*Z).trace := by
      calc
        _ = (F*(ρ*(F*F)*translate U y ρ*F)).trace := by dsimp only [X]; congr 1; noncomm_ring
        _ = _ := by rw [Matrix.trace_mul_comm, ←hF]; congr 1; noncomm_ring
    rw [rot]
  have square (P : V → unitary Mat)
      (hP : ∀ y z M, translate P y (translate P z M) = translate P (y+z) M) :
      let Y := (KrausChannel.uniformUnitary P).map X
      (Y*Y).trace.re = ∑ y, (Fintype.card V : ℝ)⁻¹ *(X*translate P y X).trace.re := by
    have hc := congrArg Complex.re (twirl_square P hP X)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, ← Finset.mul_sum] using hc
  have norm := square U (translate_add U hm)
  dsimp only at norm
  simp_rw [weight] at norm
  have full := bin_filter_map U (translate_add U hm) ρ b href f id ρ
  change (KrausChannel.uniformUnitary U).map X = F*(KrausChannel.uniformUnitary U).map ρ*F at full
  rw [full,href] at norm
  have root4 (i : d) : (Real.sqrt (Real.sqrt (b i)))^4 = b i := by
    calc _ = ((Real.sqrt (Real.sqrt (b i)))^2)^2 := by ring
         _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hb i)]
  have each (i : d) : (f (b i)*b i*f (b i))*(f (b i)*b i*f (b i)) = b i := by
    by_cases hz : b i = 0
    · simp [f,hz]
    have pos := Real.sqrt_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (hb i) (Ne.symm hz)))
    dsimp only [f]
    field_simp [pos.ne']
    nlinarith only [root4 i, congrArg (b i * ·) (root4 i)]
  simp only [F,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,
    ←Complex.ofReal_mul,Complex.ofReal_re,each,mass] at norm
  refine ⟨norm.symm,?_⟩
  intro j
  let A : Finset (Fin m) := {j}
  let T := fun i => decide (i ∈ A)
  let U' (y : V) := U (MaskAction.erase T y)
  have add (y z : V) : MaskAction.erase T (y+z) = MaskAction.erase T y + MaskAction.erase T z := by
    ext i
    cases h : T i <;> simp [MaskAction.erase,h]
  have act (y z : V) (M : Mat) : translate U' y (translate U' z M) = translate U' (y+z) M := by
    exact (translate_add U hm _ _ _).trans (congrArg (fun x => translate U x M) (add y z).symm)
  have m := square U' act
  dsimp only at m
  change _ = ∑ y, (Fintype.card V : ℝ)⁻¹ * (X * translate U (MaskAction.erase T y) X).trace.re at m
  simp_rw [weight] at m
  rw [show (∑ y, μ (MaskAction.erase T y)) = p * ∑ y, if y j=0 then μ y else 0 by
    simpa [T,A] using erase_sum A μ] at m
  have fil := bin_filter_map U (translate_add U hm) ρ b href f (MaskAction.erase T) ρ
  change (KrausChannel.uniformUnitary U').map X = F*(MaskAction.conditionalChannel T U).map ρ*F at fil
  rw [fil] at m
  exact (eq_div_iff (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0)).mpr ((mul_comm ..).trans m.symm)
