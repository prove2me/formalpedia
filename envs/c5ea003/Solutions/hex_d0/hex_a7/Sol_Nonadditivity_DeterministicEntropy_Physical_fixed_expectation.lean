-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.Physical.fixed_expectation
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:38.230857+00:00
-- url     : https://prove2.me/submissions/d28b2dd8-f7d1-47d9-a389-562bf2bcb605

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.SMFiniteShift
end Nonadditivity.SMFiniteShift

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

/-! Normalized sampling of residual rows in a product of different good blocks. -/

open Nonadditivity
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder



variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

omit [Nonempty d] in

theorem solution (P : System p N d) (ρ : DensityMatrix d) (T : Mask) (E : Mat d)
    (fixed : (MaskAction.conditionalChannel T P.U).map E = E) :
    ((state P ρ T).matrix*E).trace = (ρ.matrix*E).trace := by
  let A (z : Fin N → ZMod p) := P.U (MaskAction.erase T z)
  have add (y z : Fin N → ZMod p) : MaskAction.erase T (y+z) = MaskAction.erase T y + MaskAction.erase T z := by
    ext i; cases h : T i <;> simp [MaskAction.erase,h]
  have act (y z : Fin N → ZMod p) (X : Mat d) :
      Collision.translate A y (Collision.translate A z X) = Collision.translate A (y+z) X :=
    (Collision.translate_add P.U P.mul _ _ _).trans (congrArg (fun q => Collision.translate P.U q X) (add y z).symm)
  have term (y : Fin N → ZMod p) :
      ((A y : Mat d)*ρ.matrix*(A y : Mat d)ᴴ*E).trace = (ρ.matrix*E).trace := by
    have inv := Collision.conjugate_average A act E y
    change (KrausChannel.uniformUnitary A).map E = E at fixed
    rw [fixed] at inv
    change (A y : Mat d)*E*(A y : Mat d)ᴴ = E at inv
    have unit : (A y : Mat d)ᴴ*(A y : Mat d)=1 := Unitary.coe_star_mul_self _
    have reverse : (A y : Mat d)ᴴ*E*(A y : Mat d) = E := by
      calc
        _ = (A y : Mat d)ᴴ*((A y : Mat d)*E*(A y : Mat d)ᴴ)*(A y : Mat d) := by rw [inv]
        _ = ((A y : Mat d)ᴴ*(A y : Mat d))*E*((A y : Mat d)ᴴ*(A y : Mat d)) := by noncomm_ring
        _ = _ := by rw [unit,Matrix.one_mul,Matrix.mul_one]
    calc
      _ = ((A y : Mat d)*(ρ.matrix*(A y : Mat d)ᴴ*E)).trace := by congr 1; noncomm_ring
      _ = (ρ.matrix*((A y : Mat d)ᴴ*E*(A y : Mat d))).trace := by rw [Matrix.trace_mul_comm]; congr 1; noncomm_ring
      _ = _ := by rw [reverse]
  change (((KrausChannel.uniformUnitary A).map ρ.matrix)*E).trace = _
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map, Matrix.sum_mul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,term,sum_const,card_univ,nsmul_eq_mul,
    one_div,Complex.ofReal_inv,Complex.ofReal_natCast,←mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=Fin N → ZMod p)),one_mul]
