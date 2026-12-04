-- Prove2me | Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
-- name    : RectangleTilingsScheduledDirectionalMovie
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:38:13.203026+00:00
-- url     : https://prove2.me/theorems/2719e15c-0cc6-56e7-9b95-5de2ac34c55e
-- title:
--   RectangleTilingsScheduledDirectionalMovie

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_b8.hex_61.Def_RectangleTilingsDirectionalMovieSchedule
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The real chronology, exact top residue, and run packets are chosen
jointly from the original directional input. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000

noncomputable section

namespace ContinuousRectangleTilings



/-- Every record is tied to the original input and retains both the
event order and the exact literal run assignments. -/
structure ScheduledDirectionalMovie {ι : Type} [DecidableEq ι] (P : Finset (Box 4))
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (bottom top length gap countBound maxWidth expansion a K : ℕ) where
  events : Finset (PhysicalMovieEvent ι)
  clusters : Finset (Finset (PhysicalMovieEvent ι))
  ordered : List (Finset (PhysicalMovieEvent ι))
  band : Finset (PhysicalMovieEvent ι) → EventInterval
  partition : IsEventPartition events clusters
  count : clusters.card ≤ 3 * countBound
  order_nodup : ordered.Nodup
  order_cover : ordered.toFinset = clusters
  order_separated : ordered.Pairwise (fun C D => (band C).upper < (band D).lower)
  band_bounds : ∀ C ∈ clusters, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
    (band C).lower < (band C).upper ∧ (band C).upper ≤ A.upper movie - (top : ℤ) ∧
    (band C).width ≤ maxWidth
  padding : ℕ
  padding_positive : 0 < padding
  recodingHeight : ℕ
  recoding_periodic : (M : ℕ) ∣ recodingHeight
  recoding_fits_collector_gap : recodingHeight ≤ gap
  order_recoding_separated : ordered.Pairwise (fun C D =>
    (band C).upper + 2 * (recodingHeight : ℤ) < (band D).lower)
  run_events : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
    (if (B p).lower movie = A.lower movie then (band C).lower = A.lower movie + (bottom : ℤ)
      else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
    (if (B p).upper movie = A.upper movie then (band C).upper = A.upper movie - (top : ℤ)
      else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)
  regular_events : ∀ p ∈ I, (kind p).isBaseRun = false →
    (((B p).lower movie ≠ A.lower movie) → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
      (band C).lower + (padding : ℤ) ≤ (B p).lower movie ∧
        (B p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
    (((B p).upper movie ≠ A.upper movie) → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
      (band C).lower + (padding : ℤ) ≤ (B p).upper movie ∧
        (B p).upper movie + (padding : ℤ) ≤ (band C).upper)
  time : ActualDirectionalMovieChronology P A I B movie M kind clusters band bottom top length gap countBound
  assign : PhysicalRunIndex I kind → Finset (PhysicalMovieEvent ι)
  packet : ∀ p : PhysicalRunIndex I kind,
    ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (band (assign p))
  assigned : ∀ p, assign p ∈ ordered
  run_disjoint : Pairwise fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells
  run_avoids_physical : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells







end ContinuousRectangleTilings


