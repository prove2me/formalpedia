-- Prove2me | Theorems.hex_5b.hex_c8.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformLateBufferedMovieSchedule_beforeGap_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniformLateBufferedMovieSchedule_beforeGap_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:24:16.665807+00:00
-- url     : https://prove2.me/theorems/5bc86b1c-3a44-5473-9499-2fd82a55f114
-- title:
--   A uniform buffered movie schedule chosen before the late gap
-- statement:
--   For a four-dimensional palette satisfying the two-axis condition, the stated early source and physical size choices can be made uniformly before the final movie gap is specified. When the period, capacities, clearance, admissible hole data and neutral region satisfy the given bounds, there is a scheduled directional movie with exact padding and recoding height. Its realization assigns the corresponding nonspanning buffered packet to every physical run.
-- source:
--   Lean project Theorems/RectangleTilingsWidthFirstLateBufferedMovieSchedule.lean, lines 11–113.

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_41.hex_a5.Def_RectangleTilingsNonspanningRunAllocation
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Source splitting is performed inside the actual oriented run allocation,
before the complete movie source inventory is exported. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniformLateBufferedMovieSchedule_beforeGap_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ sourceFloor : ℕ,
    ∃ runSide K sideBound : ℕ, sourceFloor ≤ runSide ∧ 0 < runSide ∧
    ∀ gapFloor : ℕ, ∃ groupBound : ℕ,
    ∀ eventFloor bottom topFloor : ℕ, ∀ physicalFloor : ℕ → ℕ,
    ∃ g0 runPad oldSide oldBound : ℕ,
      0 < g0 ∧ physicalFloor runSide ≤ g0 ∧ runSide ≤ g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
      eventFloor ≤ runPad ∧
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ (countBound B0 basePadding _margin length gap collar : ℕ) (work : ℕ → ℕ),
      baseMinimum ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length →
      (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
    ∃ S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound
      maxWidth expansion oldSide oldBound,
    S.padding = runPad ∧ S.recodingHeight = collar ∧
    ∃ W : ScheduledMovieRealization S,
      W.expansion = expansion ∧ W.minSide = runSide ∧ W.portBound = 2 * K ∧
      ∀ r : PhysicalRunIndex I kind,
        ∃ R : NonspanningOrientedRunPacket P A (B r.val) movie (physicalRunAxis r).val
          M bottom top W.expansion W.minSide W.portBound (S.band (S.assign r))
          (runTowardCollector (S.band (S.assign r)) S.time.lo)
          buffer gapFloor guard sideBound groupBound,
        W.packet r = R.toScheduledRunPortPacket := by sorry
