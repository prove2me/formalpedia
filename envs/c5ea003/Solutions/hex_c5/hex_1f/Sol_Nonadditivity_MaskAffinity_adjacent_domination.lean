-- Prove2me | solution 1 for Nonadditivity.MaskAffinity.adjacent_domination
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:41.396808+00:00
-- url     : https://prove2.me/submissions/be00367d-cbc5-4712-8838-6b4703e91e27

import Definitions.hex_aa.hex_6f.Def_CapacityGap_MaskAffinity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-! Domination of adjacent physical masked-channel outputs. -/

open Nonadditivity
open Nonadditivity.MaskAffinity
open Channels Entropy MaskAction
open scoped MatrixOrder Matrix ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (U : (Fin m → ZMod p) → unitary (Mat d))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    ((conditionalChannel (Function.update b i true) U).output ρ).matrix ≤
      (p:ℝ) • ((conditionalChannel b U).output ρ).matrix := by
  classical
  let S := Equiv.funSplitAt i (ZMod p)
  let A (y : Fin m → ZMod p) := (U y : Mat d) * ρ.matrix * (U y : Mat d)ᴴ
  let c : ℝ := 1/Fintype.card (Fin m → ZMod p)
  have hA (y : Fin m → ZMod p) : 0 ≤ c • A y := smul_nonneg (by dsimp [c]; positivity)
    (ρ.positive.mul_mul_conjTranspose_same _).nonneg
  have havg (b' : Fin m → Bool) : ((conditionalChannel b' U).output ρ).matrix =
      ∑ y, c • A (erase b' y) := by
    change (conditionalChannel b' U).map ρ.matrix = _
    simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    apply Finset.sum_congr rfl
    intro y _
    ext u v : 1
    simp [c, A, Complex.real_smul, smul_eq_mul]
  have heq (k : ZMod p) (z : {j // j ≠ i} → ZMod p) :
      erase (Function.update b i true) (S.symm (k,z)) = erase b (S.symm (0,z)) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [erase, S, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [erase, S, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  let f (k : ZMod p) (z : {j // j ≠ i} → ZMod p) := c • A (erase b (S.symm (k,z)))
  have hsingle (z : {j // j ≠ i} → ZMod p) : f 0 z ≤ ∑ k, f k z :=
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hA _) (Finset.mem_univ 0)
  rw [havg, havg, ← S.symm.sum_comp (fun y => c • A (erase (Function.update b i true) y)),
    ← S.symm.sum_comp (fun y => c • A (erase b y)), Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [heq]
  change (∑ _ : ZMod p, ∑ z, f 0 z) ≤ (p : ℝ) • ∑ k, ∑ z, f k z
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ p,
    Finset.sum_comm (f := fun k z => f k z)]
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hsingle z)) (Nat.cast_nonneg _)
