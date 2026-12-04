-- Prove2me | Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
-- name    : RectangleTilingsScheduledRunOwnerUniqueness
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:02.314198+00:00
-- url     : https://prove2.me/theorems/e0cceac2-b6d7-518c-8459-8f3590c12fe2
-- title:
--   RectangleTilingsScheduledRunOwnerUniqueness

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves

/-! Recover the original padded run-event witness at the actual packet
assignment, independently of the allocator's choice proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem runBand_contains_original_of_contacts
    (A B : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top padding : ℕ) (band : EventInterval)
    (hLow : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hHigh : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    runBandLower A movie bottom band ≤ B.lower movie ∧
      B.upper movie ≤ runBandUpper A movie top band := by
  constructor
  · by_cases he : B.lower movie = A.lower movie
    · rw [if_pos he] at hLow
      rw [runBandLower, if_pos hLow, he]
    · rw [if_neg he] at hLow
      have hh : runBandLower A movie bottom band ≤ band.lower := by unfold runBandLower; split <;> omega
      omega
  · by_cases he : B.upper movie = A.upper movie
    · rw [if_pos he] at hHigh
      rw [runBandUpper, if_pos hHigh, he]
    · rw [if_neg he] at hHigh
      have hh : band.upper ≤ runBandUpper A movie top band := by unfold runBandUpper; split <;> omega
      omega

/-- Distinct cap-extended event windows cannot both contain the same
positive literal physical movie interval. -/
theorem ScheduledRunReserve.owner_unique {β : Type}
    {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4} {bottom top expansion : ℕ}
    (ordered : List β) (band : β → EventInterval) (owner candidate : β)
    (R : ScheduledRunReserve A B W movie normal bottom top expansion (band owner))
    (hOwner : owner ∈ ordered) (hCandidate : candidate ∈ ordered)
    (hOrder : ordered.Pairwise fun c d => (band c).upper < (band d).lower)
    (hBands : ∀ c ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band c).lower ∧
      (band c).upper ≤ A.upper movie - (top : ℤ))
    (hPositive : B.lower movie < B.upper movie)
    (hContains : runBandLower A movie bottom (band candidate) ≤ B.lower movie ∧
      B.upper movie ≤ runBandUpper A movie top (band candidate)) : owner = candidate := by
  by_contra hne
  have hO := hBands owner hOwner
  have hC := hBands candidate hCandidate
  have hRaw := R.contains_hole movie
  have hIn := R.in_band
  rcases distinct_movieBand_order ordered band hOrder hOwner hCandidate hne with h | h
  · have hs := runBands_ordered A movie bottom top (band owner) (band candidate) hO.2 hC.1 h hO.1 hC.2
    omega
  · have hs := runBands_ordered A movie bottom top (band candidate) (band owner) hC.2 hO.1 h hC.1 hO.2
    omega

namespace ScheduledDirectionalMovie

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

/-- The allocator's actual owner has exactly the original source tag
and the original early-padding inequalities. -/
theorem run_events_at_assignment
    (hPositive : ∀ r : PhysicalRunIndex I kind, (B r.val).lower movie < (B r.val).upper movie)
    (r : PhysicalRunIndex I kind) :
    Sum.inr r.val ∈ S.assign r ∧
      (if (B r.val).lower movie = A.lower movie then
        (S.band (S.assign r)).lower = A.lower movie + (bottom : ℤ)
        else (S.band (S.assign r)).lower + (S.padding : ℤ) ≤ (B r.val).lower movie) ∧
      (if (B r.val).upper movie = A.upper movie then
        (S.band (S.assign r)).upper = A.upper movie - (top : ℤ)
        else (B r.val).upper movie + (S.padding : ℤ) ≤ (S.band (S.assign r)).upper) := by
  obtain ⟨b, hb, hTag, hLow, hHigh⟩ := S.run_events r.val r.property.1 r.property.2
  have hb' : b ∈ S.ordered := by
    apply List.mem_toFinset.mp
    rw [S.order_cover]
    exact hb
  have hBounds (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧
        (S.band c).upper ≤ A.upper movie - (top : ℤ) := by
    have hc' : c ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr hc
    exact ⟨(S.band_bounds c hc').1, (S.band_bounds c hc').2.2.1⟩
  have hSame := (S.packet r).geometry.owner_unique S.ordered S.band (S.assign r) b
    (S.assigned r) hb' S.order_separated hBounds (hPositive r)
    (runBand_contains_original_of_contacts A (B r.val) movie bottom top S.padding (S.band b) hLow hHigh)
  rw [hSame]
  exact ⟨hTag, hLow, hHigh⟩

end ScheduledDirectionalMovie
end ContinuousRectangleTilings


