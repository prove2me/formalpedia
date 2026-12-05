-- Prove2me | solution 1 for Nonadditivity.ListRecovery.independent_words
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:25.961906+00:00
-- url     : https://prove2.me/submissions/97915b14-38a4-4a25-9449-2542f117ab31

import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/

open Nonadditivity
open Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]

theorem solution (S : Finset V) (k : ℕ) (h : Fintype.card K ^ k < S.card) :
    ∃ x : Fin k → V, LinearIndependent K x ∧ ∀ j, x j ∈ S := by
  classical
  obtain ⟨B,hB,hsp,hi⟩ := exists_linearIndependent K (S : Set V)
  letI : Fintype B := Fintype.ofFinite B
  let M := Submodule.span K B
  letI : Fintype M := Fintype.ofFinite M
  have hin (x : S) : (x : V) ∈ M := by
    change (x : V) ∈ Submodule.span K B
    rw [hsp]
    exact Submodule.subset_span x.property
  have hS := Fintype.card_le_of_injective (fun x : S => (⟨x.val, hin x⟩ : M))
    (fun x y hxy => Subtype.ext (congrArg (fun z : M => (z : V)) hxy))
  have hpow : Fintype.card M = Fintype.card K ^ Fintype.card B := by
    have hr : Set.range ((↑) : B → V) = B := Subtype.range_coe
    have hh := Module.card_fintype (Module.Basis.span hi)
    simpa [M, hr] using hh
  rw [Fintype.card_coe, hpow] at hS
  have hcard : k ≤ Fintype.card B := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by exact Fintype.card_pos : 0 < Fintype.card K) hn.le
    omega
  let e : Fin k ↪ B := (Fin.castLEEmb hcard).trans (Fintype.equivFin B).symm.toEmbedding
  exact ⟨fun j => (e j).val, hi.comp e e.injective, fun j => hB (e j).property⟩
