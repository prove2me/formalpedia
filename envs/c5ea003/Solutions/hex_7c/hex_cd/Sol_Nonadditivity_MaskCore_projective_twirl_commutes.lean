-- Prove2me | solution 1 for Nonadditivity.MaskCore.projective_twirl_commutes
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:47.763225+00:00
-- url     : https://prove2.me/submissions/38737515-072c-4825-bb24-a5f7e607f8bb

import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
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

open Nonadditivity
open Nonadditivity.MaskCore
open Channels Entropy
open scoped Matrix MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (a : DensityMatrix d) (y : G) :
    Commute ((KrausChannel.uniformUnitary U).output a).matrix
      ((KrausChannel.uniformUnitary U).kraus y) := by
  let T := KrausChannel.uniformUnitary U
  let b := T.output a
  let N : ℂ := Fintype.card G
  have heq : b.matrix = N⁻¹ • ∑ k, Collision.translate U k a.matrix := by
    change (KrausChannel.uniformUnitary U).map _ = _
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Collision.translate, N, Finset.smul_sum]
  have hs : Collision.translate U y b.matrix = b.matrix := by
    rw [heq]
    dsimp only [Collision.translate]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    change (∑ z, Collision.translate U y (Collision.translate U z a.matrix)) = _
    simp_rw [Collision.translate_add U hmul]
    exact Equiv.sum_comp (Equiv.addLeft y) (fun z => Collision.translate U z a.matrix)
  have hU : (U y : Mat d)ᴴ * U y = 1 := Unitary.coe_star_mul_self _
  have comm : Commute b.matrix (U y : Mat d) := by
    have h := congrArg (fun X : Mat d => X*(U y : Mat d)) hs
    dsimp only [Collision.translate] at h
    rw [Matrix.mul_assoc _ (U y : Mat d)ᴴ, hU, Matrix.mul_one] at h
    exact h.symm
  change Commute b.matrix ((Real.sqrt (1/Fintype.card G:ℝ):ℂ) • (U y : Mat d))
  exact comm.smul_right _
