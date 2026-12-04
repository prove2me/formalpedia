-- Prove2me | Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
-- name    : RectangleTilingsNativeNodeSlots
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:22:04.171352+00:00
-- url     : https://prove2.me/theorems/016617f6-9870-5f78-b3df-7a063b51a759
-- title:
--   RectangleTilingsNativeNodeSlots

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags

/-! Exact at-most-two physical branches in each event native node. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

def nativeNodeSlots (v : ↥S) : Finset (Slot S level len start top) := by
  classical
  exact Finset.univ.filter fun t => eventOwner S level len start top t = v

theorem mem_nativeNodeSlots {v : ↥S} {t : Slot S level len start top} :
    t ∈ nativeNodeSlots S level len start top v ↔ eventOwner S level len start top t = v := by
  classical
  simp [nativeNodeSlots]

/-- Both directions of the physical tag-to-native-exit relation. The
same owner cannot have two branches with the same physical normal. -/
theorem nativeNodeSlots_modes (v : ↥S) :
    let J := ↥(nativeNodeSlots S level len start top v)
    let n (t : J) := axis S level len start top t.val
    (∀ j, (eventMode S level len start top v.val).hasExit j ↔ ∃ t : J, n t = j) ∧
      Function.Injective n ∧ Fintype.card J ≤ 2 := by
  classical
  intro J n
  have hOwn (t : J) : eventOwner S level len start top t.val = v :=
    (mem_nativeNodeSlots S level len start top).mp t.property
  have hIn : Function.Injective n := by
    intro t u h
    apply Subtype.ext
    exact eventOwner_axis_injective S level len start top t.val u.val ((hOwn t).trans (hOwn u).symm) h
  have hBound (t : J) : (n t : ℕ) < 2 := by
    have h := axis_ne_vertical S level len start top t.val
    have hh : n t ≠ 2 := h
    omega
  refine ⟨?_, hIn, ?_⟩
  · intro j
    constructor
    · intro hj
      have tag (b : Bool) (ht : (v.val, b) ∈ tags S level len start top) :
          ∃ t : J, n t = (if b then 0 else 1) := by
        let t : Slot S level len start top := ⟨(v.val, b), ht⟩
        have he : eventOwner S level len start top t = v := Subtype.ext rfl
        exact ⟨⟨t, (mem_nativeNodeSlots S level len start top).mpr he⟩, rfl⟩
      have hKind : j = 0 ∨ j = 1 := by
        have h : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 := by decide
        exact h j (OpenCornerExteriorMode.hasExit_ne_vertical hj)
      rcases hKind with rfl | rfl
      · have hEnding : (v.val, true) ∈ tags S level len start top := by
          by_contra he
          by_cases hs : (v.val, false) ∈ tags S level len start top <;>
            simp [eventMode, he, hs, OpenCornerExteriorMode.hasExit] at hj
        exact tag true hEnding
      · have hStarting : (v.val, false) ∈ tags S level len start top := by
          by_contra hs
          by_cases he : (v.val, true) ∈ tags S level len start top <;>
            simp [eventMode, he, hs, OpenCornerExteriorMode.hasExit] at hj
        exact tag false hStarting
    · rintro ⟨t, rfl⟩
      have h := eventMode_hasExit S level len start top t.val
      rw [hOwn t] at h
      exact h
  · let map : J → Fin 2 := fun t => ⟨(n t : ℕ), hBound t⟩
    have hm : Function.Injective map := fun t u h => hIn (Fin.ext (congrArg (fun x : Fin 2 => x.val) h))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective map hm

end ContinuousRectangleTilings.LiteralCohortTags


