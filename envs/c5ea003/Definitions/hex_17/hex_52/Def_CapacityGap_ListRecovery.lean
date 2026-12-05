-- Prove2me | Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
-- name    : CapacityGap_ListRecovery
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:06.983955+00:00
-- url     : https://prove2.me/theorems/17520f23-04e8-5bae-92b1-f4e2554d1642
-- title:
--   List recovery for the uniform linear rectangle appearing after Schur
-- statement:
--   List recovery for the uniform linear rectangle appearing after Schur
--   complementation of an alternating form. All counts are finite.
--
--   Output words that agree with the coordinate lists at least `r` times. The independent entries of an alternating form used in a rectangular off-diagonal block. Swapping the two indices cannot collide on disjoint rows and columns. Raw query-by-added entries, with their alternating signs, and the deterministic correction computed from all entries outside the rectangle.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ListRecovery.lean

import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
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
noncomputable section
namespace Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]



 def eval {Y : Type*} [AddCommGroup Y] [Module K Y] {k : ℕ} (x : Fin k → V) :
    (V →ₗ[K] Y) →+ (Fin k → Y) where
  toFun A := fun j => A (x j)
  map_zero' := rfl
  map_add' _ _ := rfl







/-- Output words that agree with the coordinate lists at least `r` times. -/
def agreeing {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq K] (D : Q → Finset K) (r : ℕ) :
    Finset (Q → K) :=
  univ.filter fun y => r ≤ (univ.filter fun i => y i ∈ D i).card









section Alternating

open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]

/-- The independent entries of an alternating form used in a rectangular
off-diagonal block. Swapping the two indices cannot collide on disjoint rows
and columns. -/
def rectangleEdges (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j) :
    Q × B ↪ UpperPairs I where
  toFun z := if hz : row z.1 < col z.2 then ⟨(row z.1, col z.2),hz⟩
    else ⟨(col z.2, row z.1), lt_of_le_of_ne (le_of_not_gt hz) (h _ _).symm⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    dsimp only at he
    split_ifs at he with hi hi'
    · have he' := congrArg Subtype.val he
      exact Prod.ext (row.injective (congrArg Prod.fst he')) (col.injective (congrArg Prod.snd he'))
    · exact False.elim (h i j' (congrArg (fun e : UpperPairs I => e.val.1) he))
    · exact False.elim (h i' j (congrArg (fun e : UpperPairs I => e.val.1) he).symm)
    · have he' := congrArg Subtype.val he
      exact Prod.ext (row.injective (congrArg Prod.snd he')) (col.injective (congrArg Prod.fst he'))

def coordinateSplit {G T A : Type*} (e : T ↪ G) :
    (G → A) ≃ ((T → A) × ({i : G // i ∉ Set.range e} → A)) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => A)).trans
    (Equiv.prodCongr ((Equiv.ofInjective e e.injective).symm.arrowCongr (Equiv.refl A)) (Equiv.refl _))



/-- Raw query-by-added entries, with their alternating signs, and the
deterministic correction computed from all entries outside the rectangle. -/
def correctedRectangle (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    (J : UpperPairs I → K) : Matrix Q B K :=
  fun i j => (if row i < col j then J (rectangleEdges row col h (i,j))
    else -J (rectangleEdges row col h (i,j))) + C (fun e => J e.val) i j



end Alternating





/-- The bad event is defined using the actual corrected rectangular linear
map, on the same space of random alternating forms. -/
def badOn {m q b : ℕ} (row : Fin q ↪ Fin m) (col : Fin b ↪ Fin m)
    (disj : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col disj)} → K) → Matrix (Fin q) (Fin b) K)
    (r ℓ k : ℕ) : Finset (RandomForm.UpperPairs (Fin m) → K) := by
  classical
  exact univ.filter fun J => ∃ D : Fin q → Finset K, (∀ i, (D i).card ≤ ℓ) ∧
    Fintype.card K ^ k < (univ.filter fun x : Fin b → K =>
      (correctedRectangle row col disj C J).toLin' x ∈ agreeing D r).card




/-- One assignment describes the query and added coordinates and the
correction determined by the entries outside that rectangle. -/
structure Assignment (K : Type*) (m : ℕ) where
  queries : ℕ
  added : ℕ
  threshold : ℕ
  row : Fin queries ↪ Fin m
  col : Fin added ↪ Fin m
  disjoint : ∀ i j, row i ≠ col j
  correction : ({e // e ∉ Set.range (rectangleEdges row col disjoint)} → K) →
    Matrix (Fin queries) (Fin added) K



end Nonadditivity.ListRecovery


