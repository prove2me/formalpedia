-- Prove2me | Definitions.hex_da.hex_5a.Def_RectangleTilingsScheduledRunBandReadback
-- name    : RectangleTilingsScheduledRunBandReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:37:10.480863+00:00
-- url     : https://prove2.me/theorems/da5a2149-55b8-5630-8844-5a4b4178e023
-- title:
--   RectangleTilingsScheduledRunBandReadback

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Read the exact complete wrapper inventory on each allocated event band. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace ContinuousRectangleTilings

theorem ScheduledRunReserve.movie_active_iff_assignedBand {β : Type*}
    {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4} {bottom top expansion : ℕ}
    (ordered : List β) (band : β → EventInterval) (owner event : β)
    (R : ScheduledRunReserve A B W movie normal bottom top expansion (band owner))
    (hOwner : owner ∈ ordered) (hEvent : event ∈ ordered)
    (hOrdered : ordered.Pairwise fun c d => (band c).upper < (band d).lower)
    (hInterior : ∀ c ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band c).lower ∧
      (band c).upper ≤ A.upper movie - (top : ℤ))
    (z : ℤ) (hz : (band event).lower ≤ z ∧ z < (band event).upper) :
    (W.lower movie ≤ z ∧ z < W.upper movie) ↔ owner = event := by
  have hOwner' := hInterior owner hOwner
  have hEvent' := hInterior event hEvent
  constructor
  · intro hW
    by_contra hne
    rcases distinct_movieBand_order ordered band hOrdered hOwner hEvent hne with h | h
    · have hh := runBands_ordered A movie bottom top _ _ hOwner'.2 hEvent'.1 h hOwner'.1 hEvent'.2
      have hu := R.in_band.2
      have hl : runBandLower A movie bottom (band event) ≤ (band event).lower := by
        unfold runBandLower
        split
        · omega
        · exact le_rfl
      omega
    · have hh := runBands_ordered A movie bottom top _ _ hEvent'.2 hOwner'.1 h hEvent'.1 hOwner'.2
      have hl := R.in_band.1
      have hu : (band event).upper ≤ runBandUpper A movie top (band event) := by
        unfold runBandUpper
        split
        · omega
        · exact le_rfl
      omega
  · rintro rfl
    constructor
    · have h := R.movie_window.1
      unfold directionalRunWindowLower at h
      split at h <;> omega
    · have h := R.movie_window.2
      unfold directionalRunWindowUpper at h
      split at h <;> omega



end ContinuousRectangleTilings


