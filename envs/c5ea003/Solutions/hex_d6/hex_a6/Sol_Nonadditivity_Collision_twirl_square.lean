-- Prove2me | solution 1 for Nonadditivity.Collision.twirl_square
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:08.563663+00:00
-- url     : https://prove2.me/submissions/2bb6af58-93e9-4577-8aa6-5eb8aa3c8296

import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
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



private theorem translate_trace {G : Type*} (U : G → unitary (Matrix d d ℂ))
    (y : G) (X : Matrix d d ℂ) : (translate U y X).trace = X.trace := by
  unfold translate
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem translate_mul {G : Type*} (U : G → unitary (Matrix d d ℂ))
    (y : G) (X Y : Matrix d d ℂ) : translate U y (X*Y) = translate U y X * translate U y Y := by
  let M : Matrix d d ℂ := U y
  have h : Mᴴ * M = 1 := Unitary.coe_star_mul_self (U y)
  change M * (X*Y) * Mᴴ = (M * X * Mᴴ) * (M * Y * Mᴴ)
  calc
    _ = M * X * (Mᴴ * M) * Y * Mᴴ := by rw [h, Matrix.mul_one, Matrix.mul_assoc M X Y]
    _ = _ := by simp only [Matrix.mul_assoc]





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

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/


open Nonadditivity
open Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) :
    let Y := (KrausChannel.uniformUnitary U).map X
    (Y*Y).trace = ((Fintype.card G : ℂ)⁻¹) * ∑ y, (X * translate U y X).trace := by
  classical
  let D : ℂ := Fintype.card G
  have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero (α := G)
  have pair (y z : G) : (translate U y X * translate U z X).trace =
      (X * translate U (z-y) X).trace := by
    rw [← translate_trace U y (X * translate U (z-y) X), translate_mul, hact, add_sub_cancel]
  have row (y : G) : ∑ z, (X * translate U (y-z) X).trace =
      ∑ z, (X * translate U z X).trace :=
    (Equiv.subLeft y).sum_comp (fun z => (X * translate U z X).trace)
  have map_eq : (KrausChannel.uniformUnitary U).map X = D⁻¹ • ∑ y, translate U y X := by
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, translate, D, Finset.smul_sum]
  dsimp only
  rw [map_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, pair, row, Finset.sum_const, nsmul_eq_mul]
  change D⁻¹ * (D * (D⁻¹ * _)) = D⁻¹ * _
  field_simp
