-- Prove2me | Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
-- name    : RectangleTilingsActualStartingSlots
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:49:11.096095+00:00
-- url     : https://prove2.me/theorems/de6141c2-5cfe-51c2-9965-9553998dc632
-- title:
--   RectangleTilingsActualStartingSlots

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes

/-! A direct starting collar belongs to the unique literal G branch. -/
set_option autoImplicit false
set_option maxHeartbeats 2850000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

theorem mem_startingCollarSlots {t : Slot S level len start top} :
    t ∈ startingCollarSlots S level len start top ↔ t.val.2 = false ∧
      eventMode S level len start top t.val.1 = .startingParked := by
  classical
  simp [startingCollarSlots]

theorem startingSlot_axis (t : ↥(startingCollarSlots S level len start top)) :
    axis S level len start top t.val = 1 := by
  have h := ((mem_startingCollarSlots S level len start top).mp t.property).1
  simp [axis, h]

/-- Each actual starting-parked node has exactly the one G continuation
used by the direct collar construction. -/
def startingSlot_nodeEquivUnit (t : ↥(startingCollarSlots S level len start top)) :
    ↥(nativeNodeSlots S level len start top (eventOwner S level len start top t.val)) ≃ Unit := by
  let owner := eventOwner S level len start top t.val
  let here : ↥(nativeNodeSlots S level len start top owner) :=
    ⟨t.val, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have hMode : eventMode S level len start top owner.val = .startingParked :=
    ((mem_startingCollarSlots S level len start top).mp t.property).2
  obtain ⟨hTag, hInj, _⟩ := nativeNodeSlots_modes S level len start top owner
  refine ⟨fun _ => (), fun _ => here, ?_, fun x => Subsingleton.elim _ x⟩
  intro x
  apply hInj
  have hx := (hTag (axis S level len start top x.val)).mpr ⟨x, rfl⟩
  rw [hMode] at hx
  have hh : axis S level len start top x.val = 1 := by
    have h : ∀ j : Fin 3, OpenCornerExteriorMode.startingParked.hasExit j → j = 1 := by
      intro j hj
      fin_cases j <;> simp_all [OpenCornerExteriorMode.hasExit]
    exact h _ hx
  exact (startingSlot_axis S level len start top t).trans hh.symm



end ContinuousRectangleTilings.LiteralCohortTags


