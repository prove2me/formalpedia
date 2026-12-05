-- Prove2me | Definitions.hex_39.hex_10.Def_CapacityGap_DeterministicCatalogueCounting
-- name    : CapacityGap_DeterministicCatalogueCounting
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:56:11.736294+00:00
-- url     : https://prove2.me/theorems/39108076-7267-5152-9174-4852c635fa8b
-- title:
--   Exact counts in the same finite sets of upper entries as the probability bounds
-- statement:
--   Exact counts in the same finite sets of upper entries as the probability bounds.
--
--   Identify the matrix subtype with the nonsingular upper-coordinate sample space. A physical site belongs to a catalogue block whose upper entries satisfy `P`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogueCounting.lean

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Definitions.hex_f5.hex_47.Def_CapacityGap_DeterministicCatalogueLayout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

def nonsingular (b : ℕ) := (ChartCore.singular (ZMod p) b)ᶜ

theorem mem_nonsingular {b : ℕ} (J : RandomForm.UpperPairs (Fin b) → ZMod p) :
    J ∈ nonsingular p b ↔ (ChartCore.matrix J).det ≠ 0 := by
  simp only [nonsingular, Finset.mem_compl, ChartCore.singular, mem_filter, mem_univ, true_and, not_not]
  exact LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.symm.trans
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero

/-- Identify the matrix subtype with the nonsingular upper-coordinate sample space. -/
def upperEquiv (b : ℕ) : Form (ZMod p) b ≃ ↥(nonsingular p b) where
  toFun A := ⟨upper p A, (mem_nonsingular p _).mpr (by simpa using A.property.2)⟩
  invFun J := ⟨ChartCore.matrix J.val, ⟨fun i => by simp [ChartCore.matrix],
    ChartCore.entry_skew J.val⟩, (mem_nonsingular p _).mp J.property⟩
  left_inv A := Subtype.ext (matrix_upper p A)
  right_inv J := by
    apply Subtype.ext
    funext ⟨⟨i,j⟩,hlt⟩
    simp [upper, ChartCore.matrix, hlt]

def rankEquiv (h : ℕ) : Fin (count p h) ≃ ↥(nonsingular p (2*h)) :=
  (catalogue p h).trans (upperEquiv p _)









 def tagged {p h q f : ℕ} (P : Fin (count p h) → Prop) : Key p h q f → Prop
  | .inl (_,_,k) => P k
  | .inr _ => False



/-- A physical site belongs to a catalogue block whose upper entries satisfy `P`. -/
def sitePasses (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) (i : Fin (2*H)) :
    Prop := Nonadditivity.DeterministicCatalogue.tagged (fun k => P (upper p (catalogue p _ k))) (site p H i)










end Nonadditivity.DeterministicCatalogue


