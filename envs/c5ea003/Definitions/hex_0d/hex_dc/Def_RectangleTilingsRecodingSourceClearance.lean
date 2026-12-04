-- Prove2me | Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
-- name    : RectangleTilingsRecodingSourceClearance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:53.045485+00:00
-- url     : https://prove2.me/theorems/0ddc1319-1be1-53e2-ae87-38594a6f1797
-- title:
--   RectangleTilingsRecodingSourceClearance

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual stationary inventory is disjoint from the complementary
input lanes. Positive early endpoint padding suffices; no count-dependent
physical endpoint clearance is introduced. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def recodingEmitFace (C : Finset (PhysicalMovieEvent ι)) : ℤ :=
  if S.towardCollector C then (S.band C).upper else (S.band C).lower

theorem recodingEmitFace_inside (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hHeight : 0 < S.recodingHeight) :
    A.lower movie < S.recodingEmitFace C ∧ S.recodingEmitFace C < A.upper movie := by
  have hb := S.band_bounds C hC
  have hw := S.recodingInterval_inside C hC
  have hH : (0 : ℤ) < S.recodingHeight := Int.natCast_pos.mpr hHeight
  by_cases hd : S.towardCollector C = true
  · simp only [recodingEmitFace, if_pos hd]
    simp only [recodingInterval, EventInterval.recodingWindow, if_pos hd] at hw
    omega
  · simp only [recodingEmitFace, if_neg hd]
    simp only [recodingInterval, EventInterval.recodingWindow, if_neg hd] at hw
    omega

theorem regular_endpoint_ne_recodingEmitFace (C : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hHeight : 0 < S.recodingHeight)
    (q : ι) (hq : q ∈ I) (hNonrun : (kind q).isBaseRun = false) (upper : Bool) :
    (if upper then (B q).upper movie else (B q).lower movie) ≠ S.recodingEmitFace C := by
  intro he
  have hInside := S.recodingEmitFace_inside C hC hHeight
  have hPadding : (0 : ℤ) < S.padding := Int.natCast_pos.mpr S.padding_positive
  have hFaceWindow : (S.recodingInterval C).lower ≤ S.recodingEmitFace C ∧
      S.recodingEmitFace C ≤ (S.recodingInterval C).upper := by
    by_cases hd : S.towardCollector C = true
    · simp only [recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_pos hd]
      have h := Int.natCast_nonneg S.recodingHeight
      omega
    · simp only [recodingEmitFace, recodingInterval, EventInterval.recodingWindow, if_neg hd]
      have h := Int.natCast_nonneg S.recodingHeight
      omega
  cases upper
  · change (B q).lower movie = S.recodingEmitFace C at he
    have hBoundary : (B q).lower movie ≠ A.lower movie := by omega
    obtain ⟨D, hD, _, hlo, hhi⟩ := (S.regular_events q hq hNonrun).1 hBoundary
    rcases S.recodingInterval_clear C hC D hD with h | h <;> omega
  · change (B q).upper movie = S.recodingEmitFace C at he
    have hBoundary : (B q).upper movie ≠ A.upper movie := by omega
    obtain ⟨D, hD, _, hlo, hhi⟩ := (S.regular_events q hq hNonrun).2 hBoundary
    rcases S.recodingInterval_clear C hC D hD with h | h <;> omega







end ContinuousRectangleTilings.ScheduledDirectionalMovie


