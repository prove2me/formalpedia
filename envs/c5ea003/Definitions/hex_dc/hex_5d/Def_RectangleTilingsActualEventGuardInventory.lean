-- Prove2me | Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
-- name    : RectangleTilingsActualEventGuardInventory
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:59:52.696816+00:00
-- url     : https://prove2.me/theorems/dc5d2d8b-d5e7-50c6-aae5-7994b76c30e1
-- title:
--   RectangleTilingsActualEventGuardInventory

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- Actual intersection of a physical movie interval with a band.
The witness is a lattice time in both half-open intervals. -/
def HalfOpenLatticeBox.MeetsMovieBand (B : HalfOpenLatticeBox 4) (movie : Fin 4)
    (band : EventInterval) : Prop :=
  ∃ z : ℤ, (band.lower ≤ z ∧ z < band.upper) ∧ (B.lower movie ≤ z ∧ z < B.upper movie)

noncomputable def physicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) : Finset ι := by
  classical
  exact I.filter (fun p => (B p).MeetsMovieBand movie band)

theorem mem_physicalMovieBandInventory {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (p : ι) :
    p ∈ physicalMovieBandInventory I B movie band ↔
      p ∈ I ∧ (B p).MeetsMovieBand movie band := by
  classical
  simp only [physicalMovieBandInventory, Finset.mem_filter]

theorem physicalMovieBandInventory_card_le {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) :
    (physicalMovieBandInventory I B movie band).card ≤ I.card := by
  classical
  exact Finset.card_filter_le _ _







end ContinuousRectangleTilings


