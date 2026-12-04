-- Prove2me | Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
-- name    : RectangleTilingsStartingCutPartition
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:06.16899+00:00
-- url     : https://prove2.me/theorems/287b15fe-631a-5953-adb9-d0fb40d8d409
-- title:
--   RectangleTilingsStartingCutPartition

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior

/-! The literal cut inventory after splitting off each starting collar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

def startingCollarSlots : Finset (Slot S level len start top) := by
  classical
  exact Finset.univ.filter fun t => t.val.2 = false ∧
    eventMode S level len start top t.val.1 = .startingParked

def slotCut (t : Slot S level len start top) : Cut S level len start top :=
  ⟨height level len t.val, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩

def slotRawInput (F carrier : ι → Finset (Site 3)) (t : Slot S level len start top) : Finset (Site 3) :=
  if t.val.2 then F t.val.1 else carrier t.val.1 \ F t.val.1

def slotTrimmedInput (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (t : Slot S level len start top) : Finset (Site 3) := by
  classical
  exact if h : t ∈ startingCollarSlots S level len start top then (C ⟨t, h⟩).remainingG
    else slotRawInput S level len start top F carrier t



end ContinuousRectangleTilings.LiteralCohortTags


