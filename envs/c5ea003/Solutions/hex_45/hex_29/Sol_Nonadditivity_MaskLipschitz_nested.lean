-- Prove2me | solution 1 for Nonadditivity.MaskLipschitz.nested
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:46.65453+00:00
-- url     : https://prove2.me/submissions/5a5f7004-5770-41ec-8eba-7869f47d8f3c

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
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
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_1a.hex_81.Thm_Nonadditivity_MaskChains_nested_cost
import Theorems.hex_83.hex_2a.Thm_Nonadditivity_MaskLipschitz_adjacent

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! One retained coordinate changes the physical deficit by between zero
and log p nats, since forgetting it averages just p conjugate states. -/

open Nonadditivity
open Nonadditivity.MaskLipschitz
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (ρ : DensityMatrix d)
    (s t : Finset (Fin m)) (hst : s ⊆ t) :
    let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
    0 ≤ S s-S t ∧ S s-S t ≤ ((t.card-s.card : ℕ):ℝ)*Real.log p := by
  let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
  have step (a : Finset (Fin m)) (i : Fin m) (hi : i∉a) :
      0 ≤ -S (insert i a)-(-S a) ∧ -S (insert i a)-(-S a) ≤ Real.log p := by
    let b (j : Fin m) := decide (j∈a)
    have on : Function.update b i true = fun j => decide (j∈insert i a) := by
      funext j; by_cases eq : j=i
      · subst j; simp
      · simp [b,eq,Function.update_of_ne]
    have off : Function.update b i false = b := by
      have h : b i=false := by simp [b,hi]
      rw [← h,Function.update_eq_self]
    have h := adjacent U W hcard horth hconj b i ρ
    dsimp only at h
    rw [on,off] at h
    change 0 ≤ S a-S (insert i a) ∧ _ ≤ _ at h
    constructor <;> linarith only [h.1,h.2]
  have h := MaskChains.nested_cost (fun a => -S a) (Real.log p) step s t hst
  change 0 ≤ S s-S t ∧ S s-S t ≤ _
  constructor <;> linarith only [h.1,h.2]
