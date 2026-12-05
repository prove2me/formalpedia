-- Prove2me | solution 1 for Nonadditivity.BlockRecovery.sum_questions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:10:23.959534+00:00
-- url     : https://prove2.me/submissions/43d9f084-0bb3-436f-af0b-6dbd74bd83d6

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_46.hex_e9.Def_CapacityGap_PosteriorEntropy
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.TreeNodes
end Nonadditivity.TreeNodes

/-! Summing actual cq conditional information for separate channel uses.
The word coordinates can have different finite alphabets in different
uses, and their joint law is arbitrary. -/

open Nonadditivity
open Finset Entropy TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in

theorem solution (D : Finset X → ℝ) (leaf : ∀ s : Finset X, s.card≤1 → 0≤D s)
    (n : ℕ) (Y : Fin n → Type*) [∀ j,Fintype (Y j)] [∀ j,DecidableEq (Y j)]
    (f : ∀ i, X → Y i) (cost : Fin n → X → ℝ)
    (node : ∀ i s, (∑ y, D (cell s (f i) y)) - (∑ x ∈ s, cost i x) ≤ D s)
    (s : Finset X) (separates : ∀ x ∈ s, ∀ y ∈ s, (∀ i, f i x=f i y) → x=y) :
    -(∑ x ∈ s, ∑ i, cost i x) ≤ D s := by
  induction n generalizing s with
  | zero =>
    simpa using leaf s (Finset.card_le_one.mpr fun x hx y hy => separates x hx y hy (fun i => Fin.elim0 i))
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    let h (i : Fin n) := cost i.succ
    have tail (y : Y 0) : -(∑ x ∈ cell s (f 0) y, ∑ i : Fin n, h i x) ≤ D (cell s (f 0) y) := by
      apply ih (fun i => Y i.succ) g h (fun i => node i.succ)
      intro x hx z hz agree
      have a := (mem_filter.mp hx)
      have b := (mem_filter.mp hz)
      apply separates x a.1 z b.1
      intro i
      exact Fin.cases (a.2.trans b.2.symm) (fun j => agree j) i
    have prev := sum_le_sum (s:=univ) fun y _ => tail y
    rw [Finset.sum_neg_distrib,cell_sum] at prev
    have first := node 0 s
    simp only [Fin.sum_univ_succ,Finset.sum_add_distrib]
    dsimp only [h] at prev
    linarith only [prev,first]
