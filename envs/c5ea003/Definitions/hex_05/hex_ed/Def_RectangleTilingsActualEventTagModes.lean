-- Prove2me | Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
-- name    : RectangleTilingsActualEventTagModes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:16:45.980897+00:00
-- url     : https://prove2.me/theorems/05ed92a6-9713-5ad6-ba9a-c065bd15939d
-- title:
--   RectangleTilingsActualEventTagModes

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Assign the native ports to the literal endpoint tags in one physical band. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

noncomputable def regularPhysicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (kind : ι → DirectionalHoleKind movie)
    (band : EventInterval) : Finset ι := by
  classical
  exact (physicalMovieBandInventory I B movie band).filter (fun p => (kind p).isBaseRun = false)

theorem mem_regularPhysicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (kind : ι → DirectionalHoleKind movie)
    (band : EventInterval) (p : ι) :
    p ∈ regularPhysicalMovieBandInventory I B movie kind band ↔
      (p ∈ I ∧ (B p).MeetsMovieBand movie band) ∧ (kind p).isBaseRun = false := by
  classical
  rw [regularPhysicalMovieBandInventory, Finset.mem_filter, mem_physicalMovieBandInventory]

theorem regularPhysicalMovieBandInventory_card_le {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (kind : ι → DirectionalHoleKind movie)
    (band : EventInterval) :
    (regularPhysicalMovieBandInventory I B movie kind band).card ≤ I.card := by
  classical
  exact (Finset.card_filter_le _ _).trans (physicalMovieBandInventory_card_le I B movie band)

namespace LiteralCohortTags

/-- A starting port is the carrier complement and an ending port the
physical footprint. Their literal membership fixes the native mode. -/
def eventMode {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (p : ι) : OpenCornerExteriorMode := by
  classical
  exact if (p, false) ∈ tags S level len start top then
    if (p, true) ∈ tags S level len start top then .startAndEnd else .startingParked
  else if (p, true) ∈ tags S level len start top then .ending else .parked

def eventOwner {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (t : Slot S level len start top) : ↥S :=
  ⟨t.val.1, (mem_tags.mp t.property).1⟩

theorem eventMode_hasExit {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (t : Slot S level len start top) :
    (eventMode S level len start top (eventOwner S level len start top t)).hasExit
      (axis S level len start top t) := by
  classical
  obtain ⟨⟨p, b⟩, ht⟩ := t
  cases b
  · by_cases h : (p, true) ∈ tags S level len start top <;>
      simp [eventMode, eventOwner, axis, OpenCornerExteriorMode.hasExit, ht, h]
  · by_cases h : (p, false) ∈ tags S level len start top <;>
      simp [eventMode, eventOwner, axis, OpenCornerExteriorMode.hasExit, ht, h]

theorem eventOwner_axis_injective {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (t u : Slot S level len start top)
    (hOwner : eventOwner S level len start top t = eventOwner S level len start top u)
    (hAxis : axis S level len start top t = axis S level len start top u) : t = u := by
  by_contra hn
  have h : port S level len start top t = port S level len start top u :=
    congrArg (fun p : ↥S => p.val) hOwner
  exact (axis_ne_of_same_port S level len start top t u hn h) hAxis

end LiteralCohortTags

end ContinuousRectangleTilings


