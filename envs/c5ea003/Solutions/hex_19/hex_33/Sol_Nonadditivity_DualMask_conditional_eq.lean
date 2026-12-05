-- Prove2me | solution 1 for Nonadditivity.DualMask.conditional_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:16.331156+00:00
-- url     : https://prove2.me/submissions/a8092bb4-8bd8-413f-a979-c46f969d26a5

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_e1.hex_29.Thm_Nonadditivity_DualMask_uniform_onto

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

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/
noncomputable section
namespace Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

















theorem sample_onto (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (mask : I → Bool) :
    Function.Surjective (sample B ha hn mask) := by
  intro z
  let y := (dual B hn).symm (-z.val)
  have hy : -dual B hn y=z.val := by simp [y]
  have hz : ∀ i, mask i=true → y i=0 := (annihilator B ha hn mask y).mp (hy ▸ z.property)
  have he : erase mask y=y := by
    funext i
    cases hi : mask i <;> simp [erase,hi,hz i]
  refine ⟨y,Subtype.ext ?_⟩
  change -dual B hn (erase mask y)=z.val
  rw [he,hy]





end Nonadditivity.DualMask

end

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/

open Nonadditivity
open Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

omit [Nonempty d] in

theorem solution {m : ℕ} (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (X : Representation B d) (mask : Fin m → Bool)
    (b : Matrix d d ℂ) :
    (MaskAction.conditionalChannel mask (displacement B ha hn X)).map b =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ • ∑ z : B.orthogonal (retained mask),
      X.W z.val * b * (X.W z.val)ᴴ := by
  classical
  ext i j
  let F (z : B.orthogonal (retained mask)) := (X.W z.val*b*(X.W z.val)ᴴ) i j
  let s := sample B ha hn mask
  have h := uniform_onto s.toAddMonoidHom (sample_onto B ha hn mask) F
  simp only [MaskAction.conditionalChannel,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  change (∑ y, (1/(Fintype.card (Fin m → ZMod p):ℂ))*F (s y)) =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ * ∑ z, F z
  rw [←Finset.mul_sum]
  simpa only [one_div,div_eq_inv_mul,mul_one] using h
