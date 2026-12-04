-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesLeft_of_forwardOrdinaryCells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:32:02.107039+00:00
-- url     : https://prove2.me/submissions/43cfeb84-03e2-446a-aa83-92def9ae4570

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_3f.hex_59.Def_RectangleTilingsPreparedActualOutsideHalves
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_cb.hex_84.Def_RectangleTilingsChronologyEndpointPlacement
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_a9.hex_7d.Def_RectangleTilingsCausalOutsideBank
import Definitions.hex_cc.hex_bc.Def_RectangleTilingsCausalEndpointArrayPlacement
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_b0.hex_f6.Def_RectangleTilingsActualLeftOutsideData
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Theorems.hex_fd.hex_70.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_forwardSuffix_gap_inventory
import Theorems.hex_5a.hex_27.Thm_ContinuousRectangleTilings_ProjectedArray_RightEdgeStageSource_projected_seed
import Theorems.hex_06.hex_25.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_exists_actualLeftOutsideData_from_ownedCells
import Theorems.hex_18.hex_94.Thm_ContinuousRectangleTilings_ScheduledDirectionalMovie_exists_forwardEventChronology

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)







theorem cell_positive {k : ℕ} (hk : k < C.count) : (C.cell k).lower < (C.cell k).upper := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact C.increasing k hk



theorem cell_next {k : ℕ} (hk : k + 1 < C.count) : (C.cell k).upper = (C.cell (k + 1)).lower := by
  rw [C.cell_upper (by omega), C.cell_lower hk]















end LiteralMovieChronology







end ContinuousRectangleTilings

end

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)









theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega







end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Chronological assembly of literal batches chosen during construction.
Previous batches occupy only their parked columns and later batches do
not enter the present slab. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical BigOperators

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  (C : LiteralMovieChronology start finish M)



namespace OutsideCellBatch

variable {C} {base : Finset (Site 3)}



variable (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)















theorem priorFootprint_congr {E : ∀ k : Fin C.count, OutsideCellBatch C movie base k}
    (k : ℕ) (h : ∀ j : Fin C.count, j.val < k → D j = E j) :
    priorFootprint D k = priorFootprint E k := by
  unfold priorFootprint
  exact Finset.biUnion_congr rfl (fun j hj => congrArg parkedFootprint (h j (Finset.mem_filter.mp hj).2))















end OutsideCellBatch
end ContinuousRectangleTilings.ProjectedArray

end

/-! Build each outside cell from the births already chosen, then assemble
the movie in that same chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}







theorem exists_causal_cellBatches (physical : Finset (Site 4)) (initial : ArrayBoundary P movie scale)
    (valid : ∀ k : Fin C.count, OutsideCellBatch C movie base k → ArrayBoundary P movie scale → Prop)
    (build : ∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count),
      state 0 = initial →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        valid k batch after ∧ CellPositive physical (priorFootprint D k.val) batch (state k.val) after) :
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  classical
  have hPrefix (n : ℕ) (hLimit : n ≤ C.count) :
      ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
        (state : ℕ → ArrayBoundary P movie scale),
        state 0 = initial ∧ ∀ k : Fin C.count, k.val < n → valid k (D k) (state (k.val + 1)) ∧
          CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
    induction n with
    | zero => exact ⟨fun k => OutsideCellBatch.empty k, fun _ => initial, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
        obtain ⟨D, state, hFirst, hPrevious⟩ := ih (by omega)
        let k : Fin C.count := ⟨n, hLimit⟩
        obtain ⟨batch, after, hValid, hCell⟩ := build D state k hFirst hPrevious
        let E := Function.update D k batch
        let next := Function.update state (n + 1) after
        have hPrior (m : ℕ) (hm : m ≤ n) : priorFootprint E m = priorFootprint D m := by
          apply priorFootprint_congr E
          intro j hj
          have hne : j ≠ k := fun h => (ne_of_lt (hj.trans_le hm)) (congrArg Fin.val h)
          exact Function.update_of_ne hne _ _
        refine ⟨E, next, ?_, ?_⟩
        · simpa only [next, Function.update_of_ne (show 0 ≠ n + 1 by omega)] using hFirst
        · intro j hj
          have hLe : j.val ≤ n := Nat.lt_succ_iff.mp hj
          by_cases he : j = k
          · subst j
            change valid k (E k) (next (n + 1)) ∧
              CellPositive physical (priorFootprint E n) (E k) (next n) (next (n + 1))
            rw [hPrior n le_rfl]
            simpa only [E, next, Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self n))]
              using And.intro hValid hCell
          · have hlt : j.val < n := lt_of_le_of_ne hLe (fun hv => he (Fin.ext hv))
            obtain ⟨hValidOld, hCellOld⟩ := hPrevious j hlt
            rw [hPrior j.val hLe]
            simpa only [E, next, Function.update_of_ne he,
              Function.update_of_ne (show j.val ≠ n + 1 by omega),
              Function.update_of_ne (show j.val + 1 ≠ n + 1 by omega)] using And.intro hValidOld hCellOld
  obtain ⟨D, state, hInitial, hCertificates⟩ := hPrefix C.count le_rfl
  exact ⟨D, state, hInitial, fun k => hCertificates k k.isLt⟩



/-- An empty gap keeps the actual array inventory. The positive projected
tiling comes from the preceding cell's exact right edge. -/
theorem CellPositive.wait (k : Fin C.count) (physical previousWorld : Finset (Site 4))
    (prior : Finset (Site 3)) (held : ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPrevious : RightEdgeStageSource M base previousWorld held (C.cell k.val).lower)
    (hRead : cellWorld physical prior (empty (movie := movie) (base := base) k) ∩
          slit (base := base) (C := C) (movie := movie) k.val =
        extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
          (maskedMovieSlice movie ((C.cell k.val).lower - 1) previousWorld base)) :
    CellPositive physical prior (empty (base := base) k) held held := by
  let W := C.cell k.val
  let L := held.periodicRepresentative M
  have hWidth : 0 < W.width := by
    apply Int.natCast_pos.mp
    rw [W.width_cast]
    exact sub_pos.mpr (C.cell_positive k.isLt)
  have hPeriod : (M : ℕ) ∣ W.width := C.cell_width_dvd k.isLt
  have hEnd : W.lower + (W.width : ℤ) = W.upper := by have h := W.width_cast; omega
  have hPhase : L.PhaseMatched M held :=
    ArrayBoundary.phaseMatched_symm (held.periodicRepresentative_phase M)
  obtain ⟨hPhysical, hHeld, hPositive⟩ := hPrevious.projected_seed
  have ht : PositiveArrayStage base L L
      (cellWorld physical prior (empty (movie := movie) (base := base) k) ∩
        slit (movie := movie) (base := base) (C := C) k.val) W.lower W.width := by
    rw [hRead]
    apply PositiveArrayStage.constantInventory_of_projected_tiling M L base _ _ _ hM hPeriod hPhysical
    · intro p hp
      refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWidth hPeriod), ?_⟩
      intro u hu
      have hFoot : u ∈ L.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
      rw [hPhase.footprintSupport_eq] at hFoot
      exact hHeld hFoot
    · simpa only [hPhase.footprintSupport_eq] using hPositive
  exact ⟨L, L, hPhase, hPhase, ht, .constant L W.lower W.width hWidth hEnd ht hPhase⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! The next gap reads its stationary mask from the literal right edge of
the previously constructed batch, before any future batches are known. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

theorem priorFootprint_subset (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) (k : ℕ) :
    priorFootprint D k ⊆ base := by
  unfold priorFootprint parkedFootprint
  exact Finset.biUnion_subset.mpr (fun j _ => Finset.biUnion_subset.mpr (fun p _ => (D j).parked_inside p))

theorem priorFootprint_succ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k) (k : Fin C.count) :
    priorFootprint D (k.val + 1) = priorFootprint D k.val ∪ parkedFootprint (D k) := by
  have hKeys : ((Finset.univ : Finset (Fin C.count)).filter (fun j => j.val < k.val + 1)) =
      insert k ((Finset.univ : Finset (Fin C.count)).filter (fun j => j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, Fin.ext_iff]
    omega
  unfold priorFootprint
  rw [hKeys, Finset.biUnion_insert, Finset.union_comm]

theorem cellWorld_right_edge (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {j : Fin C.count} (B : OutsideCellBatch C movie base j)
    (hPrior : prior ⊆ base)
    (hStrict : ∀ p, (B.original p).arrival + ((B.original p).arrivalWidth : ℤ) < (C.cell j.val).upper)
    (hParked : ∀ p, (B.parked p).outgoing.start < (C.cell j.val).upper) :
    let z := (C.cell j.val).upper - 1
    maskedMovieSlice movie z (cellWorld physical prior B) base =
      maskedMovieSlice movie z physical base ∪ (prior ∪ parkedFootprint B) := by
  intro z
  let W := C.cell j.val
  have hClock := W.width_cast
  have hAfter : z < W.lower + (W.width : ℤ) := by dsimp only [z, W] at *; omega
  have hBefore : W.lower ≤ z := by
    have h := C.cell_positive j.isLt
    dsimp only [z, W]
    omega
  ext u
  simp only [maskedMovieSlice, cellWorld, mem_projectedRegionSlice, Finset.mem_inter,
    Finset.mem_union, parkedFootprint, Finset.mem_biUnion, Finset.mem_univ, true_and]
  let point := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u
  have hOld : point ∈ extrudedRegion movie W.lower W.width prior ↔ u ∈ prior := by
    rw [mem_extrudedRegion movie W.lower W.width prior point]
    simp only [point, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
      hBefore, hAfter, true_and]
  have hX (p : Fin B.count) : point ∉ (B.original p).cells := by
    intro hp
    have hh := (((B.original p).movieCells_mem point).mp hp).2.1
    simp only [point, Fin.insertNth_apply_same] at hh
    have hs := hStrict p
    dsimp only [z] at hh
    omega
  have hY (p : Fin B.count) : point ∈ (B.parked p).cells ↔ u ∈ (B.parked p).outgoing.footprint.finsetCells := by
    rw [(B.parked p).movieCells_mem]
    simp only [point, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    have hs := hParked p
    have ha := (C.cell_bounds j.isLt).2.trans (B.parked_end p)
    have hw := Int.natCast_nonneg (B.parked p).arrivalWidth
    dsimp only [z]
    exact ⟨fun h => h.2.2, fun hu => ⟨by omega, by omega, hu⟩⟩
  change ((point ∈ physical ∨ point ∈ extrudedRegion movie W.lower W.width prior ∨
      ∃ p, point ∈ (B.original p).cells ∨ point ∈ (B.parked p).cells) ∧ u ∈ base) ↔
    ((point ∈ physical ∧ u ∈ base) ∨ u ∈ prior ∨ ∃ p, u ∈ (B.parked p).outgoing.footprint.finsetCells)
  simp only [hOld, hX, hY, false_or]
  constructor
  · rintro ⟨hPhys | hPrior' | hPort, hBase⟩
    · exact Or.inl ⟨hPhys, hBase⟩
    · exact Or.inr (Or.inl hPrior')
    · exact Or.inr (Or.inr hPort)
  · rintro (⟨hPhys, hBase⟩ | hPrior' | ⟨p, hp⟩)
    · exact ⟨Or.inl hPhys, hBase⟩
    · exact ⟨Or.inr (Or.inl hPrior'), hPrior hPrior'⟩
    · exact ⟨Or.inr (Or.inr ⟨p, hp⟩), B.parked_inside p hp⟩

theorem CellPositive.wait_after_local_batch {P : Finset (Box 4)} {scale : ℕ}
    (physical : Finset (Site 4)) {j k : Fin C.count} (B : OutsideCellBatch C movie base j)
    (prior : Finset (Site 3)) (hPrior : prior ⊆ base)
    (hAdjacent : j.val + 1 = k.val)
    (hStrict : ∀ p, (B.original p).arrival + ((B.original p).arrivalWidth : ℤ) < (C.cell j.val).upper)
    (hParked : ∀ p, (B.parked p).outgoing.start < (C.cell j.val).upper)
    (before held : ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPrevious : CellPositive physical prior B before held)
    (hPhysical : physical ∩ slit (movie := movie) (base := base) (C := C) k.val =
      extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
        (maskedMovieSlice movie ((C.cell k.val).lower - 1) physical base)) :
    CellPositive physical (prior ∪ parkedFootprint B) (empty (base := base) k) held held := by
  have hEdge : (C.cell j.val).upper = (C.cell k.val).lower := by
    simpa only [hAdjacent] using C.cell_next (k := j.val) (show j.val + 1 < C.count by rw [hAdjacent]; exact k.isLt)
  obtain ⟨_, _, _, _, _, hSeed⟩ := hPrevious
  rw [hEdge] at hSeed
  apply CellPositive.wait k physical (cellWorld physical prior B) _ held hM hSeed
  have hRead := cellWorld_right_edge physical prior B hPrior hStrict hParked
  dsimp only at hRead
  rw [hEdge] at hRead
  rw [hRead]
  have hInside : prior ∪ parkedFootprint B ⊆ base := Finset.union_subset hPrior
    (Finset.biUnion_subset.mpr (fun p _ => B.parked_inside p))
  have hNoPorts : (Finset.univ : Finset (Fin (empty (movie := movie) (base := base) k).count)) = ∅ := by
    change (Finset.univ : Finset (Fin 0)) = ∅
    exact Finset.univ_eq_empty
  simp only [cellWorld, hNoPorts, Finset.biUnion_empty, Finset.union_empty, Finset.union_inter_distrib_right, hPhysical]
  ext u
  simp only [slit, mem_extrudedRegion, Finset.mem_union, Finset.mem_inter]
  constructor
  · tauto
  · rintro ⟨hl, hu, hPhys | hLane⟩
    · exact Or.inl ⟨hl, hu, hPhys⟩
    · exact Or.inr ⟨⟨hl, hu, hLane⟩, hl, hu, hInside (Finset.mem_union.mpr hLane)⟩



theorem empty_strictAtRight (k : Fin C.count) : (empty (movie := movie) (base := base) k).StrictAtRight :=
  fun p => Fin.elim0 p

theorem exists_causalBatches_of_taggedEvents {α : Type} {P : Finset (Box 4)} {scale : ℕ}
    (tag : ℕ → Option α) (physical : Finset (Site 4)) (initial : ArrayBoundary P movie scale)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hFirstGap : ∀ k : Fin C.count, k.val = 0 → tag k.val = none →
      CellPositive physical ∅ (empty (movie := movie) (base := base) k) initial initial)
    (hStationary : ∀ k : Fin C.count, tag k.val = none →
      physical ∩ slit (movie := movie) (base := base) (C := C) k.val =
        extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
          (maskedMovieSlice movie ((C.cell k.val).lower - 1) physical base))
    (batchGood : ∀ k : Fin C.count, OutsideCellBatch C movie base k → Prop)
    (stateGood : ℕ → ArrayBoundary P movie scale → Prop)
    (hInitialGood : stateGood 0 initial)
    (hGapBatch : ∀ k : Fin C.count, tag k.val = none → batchGood k (empty k))
    (hGapState : ∀ (k : Fin C.count) (held : ArrayBoundary P movie scale),
      tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) :
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : α),
      tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
          CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro valid buildEvent
  apply OutsideCellBatch.exists_causal_cellBatches physical initial valid
  intro D state k hInit hPrevious
  have hCurrent : stateGood k.val (state k.val) := by
    by_cases hk : k.val = 0
    · rwa [hk, hInit]
    · let j : Fin C.count := ⟨k.val - 1, by omega⟩
      have hPrev : j.val < k.val := by dsimp only [j]; omega
      have h := (hPrevious j hPrev).1.2.2.2
      have hNext : j.val + 1 = k.val := by dsimp only [j]; omega
      rwa [hNext] at h
  cases ht : tag k.val with
  | none =>
      by_cases hk : k.val = 0
      · have hprior : priorFootprint D k.val = ∅ := by simp [priorFootprint, hk]
        have hFirst := hFirstGap k hk ht
        have hState : state k.val = initial := by rw [hk, hInit]
        refine ⟨empty k, state k.val, ⟨fun _ => rfl, empty_strictAtRight k,
          hGapBatch k ht, hGapState k _ ht hCurrent⟩, ?_⟩
        rwa [hprior, hState]
      have hPos := Nat.pos_of_ne_zero hk
      let j : Fin C.count := ⟨k.val - 1, by omega⟩
      have hAdj : j.val + 1 = k.val := by dsimp only [j]; omega
      have hPrev : j.val < k.val := by dsimp only [j]; omega
      obtain ⟨hOld, hStage⟩ := hPrevious j hPrev
      have hWait := CellPositive.wait_after_local_batch physical (D j)
        (priorFootprint D j.val) (priorFootprint_subset D j.val) hAdj
        (fun p => (hOld.2.1 p).1) (fun p => (hOld.2.1 p).2)
        (state j.val) (state (j.val + 1)) hM hStage (hStationary k ht)
      have hSupport : priorFootprint D j.val ∪ parkedFootprint (D j) = priorFootprint D k.val := by
        rw [← priorFootprint_succ D j, hAdj]
      rw [hSupport, hAdj] at hWait
      exact ⟨empty k, state k.val, ⟨fun _ => rfl, empty_strictAtRight k,
        hGapBatch k ht, hGapState k _ ht hCurrent⟩, hWait⟩
  | some c =>
      obtain ⟨batch, after, hStrict, hGood, hNext, hCell⟩ := buildEvent D state k c ht hInit hCurrent hPrevious
      refine ⟨batch, after, ⟨?_, hStrict, hGood, hNext⟩, hCell⟩
      intro h
      rw [ht] at h
      cases h

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Construct the actual forward suffix successively. Only genuine
event cells need a new local construction, while every intervening
gap derives positivity from the last selected cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem exists_causalForwardBatches_of_actual_events (F : S.ForwardEventChronology)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) {scale : ℕ}
    (initial : ArrayBoundary P movie scale)
    (batchGood : ∀ k : Fin F.timeline.count,
      OutsideCellBatch F.timeline movie (projectedLatticeBox A movie).finsetCells k → Prop)
    (stateGood : ℕ → ArrayBoundary P movie scale → Prop) (hInitialGood : stateGood 0 initial)
    (hGapBatch : ∀ k : Fin F.timeline.count, F.tag k.val = none → batchGood k (empty k))
    (hGapState : ∀ (k : Fin F.timeline.count) (held : ArrayBoundary P movie scale),
      F.tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) :
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.forwardEvents),
      F.tag k.val = some c → state 0 = initial → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive W.wrappedPhysical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive W.wrappedPhysical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = initial ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive W.wrappedPhysical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro C base valid buildEvent
  refine OutsideCellBatch.exists_causalBatches_of_taggedEvents F.tag W.wrappedPhysical initial hM
    (fun k hzero h => (not_lt_of_ge hzero.le ((F.gap_previous k.val k.isLt h).1)).elim) ?_ batchGood stateGood
    hInitialGood hGapBatch hGapState buildEvent
  intro k hGap
  obtain ⟨V, hAt, hRead⟩ := W.forwardSuffix_gap_inventory F k.val k.isLt hGap hLength hCollar
    minimum bound clearance hGeom hSep hZero
  rw [hAt]
  exact hRead

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! Actual ordinary event constructors compose along the two independently
oriented outside clocks, using only already certified cells as history. -/
set_option autoImplicit false
set_option maxHeartbeats 9900000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι τ κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {phase : Site 3} {side bankGap bankMargin ports : ℕ}
  (L : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys J O side bankGap bankMargin)
  {events mesh arrayGap slotsPerBirth arraysPerSlot scale : ℕ}
  (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
  (cap : ArrayBoundary P movie scale)

theorem exists_ownedCausalForwardOrdinaryHalf (F : S.ForwardEventChronology)
    (address : Fin F.timeline.count × Fin ports ↪ τ)
    (stock : PeriodicMovieClip M movie → Prop) (terminalWidth inset : ℕ)
    (owner : ↥S.forwardEvents → Finset (Site 4))
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hInitial : Nonempty (CausalOrdinaryArrayState room false mesh arrayGap slotsPerBirth arraysPerSlot cap 0 cap)) :
    let C := F.timeline
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := W.wrappedPhysical
    let batchGood (k : Fin C.count) (D : OutsideCellBatch C movie base k) :=
      Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset W.wrappedPhysical ((F.tag k.val).elim ∅ owner) D)
    let stateGood (k : ℕ) (A' : ArrayBoundary P movie scale) :=
      Nonempty (CausalOrdinaryArrayState room false mesh arrayGap slotsPerBirth arraysPerSlot cap k A')
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (F.tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.forwardEvents),
      F.tag k.val = some c → state 0 = cap → stateGood k.val (state k.val) →
      (∀ j : Fin C.count, j.val < k.val → valid j (D j) (state (j.val + 1)) ∧
        CellPositive physical (priorFootprint D j.val) (D j) (state j.val) (state (j.val + 1))) →
      ∃ batch : OutsideCellBatch C movie base k, ∃ after : ArrayBoundary P movie scale,
        batch.StrictAtRight ∧ batchGood k batch ∧ stateGood (k.val + 1) after ∧
        CellPositive physical (priorFootprint D k.val) batch (state k.val) after) →
    ∃ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale),
      state 0 = cap ∧ ∀ k : Fin C.count, valid k (D k) (state (k.val + 1)) ∧
        CellPositive physical (priorFootprint D k.val) (D k) (state k.val) (state (k.val + 1)) := by
  intro C base physical batchGood stateGood valid build
  apply W.exists_causalForwardBatches_of_actual_events F hLength hCollar minimum bound clearance
    hGeom hSep hZero hM cap batchGood stateGood hInitial _ _ build
  · intro k hk
    simpa only [batchGood, hk, Option.elim_none] using
      (show Nonempty (OwnedBankCell (P := P) L address stock terminalWidth inset W.wrappedPhysical ∅ (OutsideCellBatch.empty k)) from
        ⟨OwnedBankCell.empty L address stock terminalWidth inset W.wrappedPhysical k⟩)
  · rintro k held _ ⟨X⟩
    exact ⟨X.wait⟩



end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The chronological cells with actual event tags partition the real
run channels into their two sides. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem LiteralMovieChronology.biUnion_optional_tag {α β : Type} [Fintype α]
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    (tag : ℕ → Option α) (hTag : ∀ a, ∃ k < C.count, tag k = some a) (owner : α → Finset β) :
    (Finset.univ : Finset (Fin C.count)).biUnion (fun k => (tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner := by
  ext x
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    cases he : tag k.val with
    | none => simp [he] at hk
    | some a => exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simpa only [he, Option.elim_some] using hk⟩
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, he⟩ := hTag a
    exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, by simpa only [he, Option.elim_some] using ha⟩

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem ForwardEventChronology.channelOwner_union {β : Type} (F : S.ForwardEventChronology)
    (owner : ↥S.forwardEvents → Finset β) :
    (Finset.univ : Finset (Fin F.timeline.count)).biUnion (fun k => (F.tag k.val).elim ∅ owner) =
      Finset.univ.biUnion owner :=
  F.timeline.biUnion_optional_tag F.tag F.original_cells owner





end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! Execute the forward tagged schedule and feed its exact bank and array
history to the left collector. -/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization OutsideCellBatch StraightMovieBridge
open scoped Classical

namespace ProjectedArray.OutsideCellBatch.FixedBankCertificate



end ProjectedArray.OutsideCellBatch.FixedBankCertificate

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))









theorem producesLeft_of_forwardOrdinaryCells_p2mProof_1fcc29e37a6f (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (stock : PeriodicMovieClip M movie → Prop)
    (hStock : ∀ p, stock p → OutsidePortGeometry (projectedLatticeBox A movie) p U.cutoff U.machine.terminalWidth
      U.machine.phasePad U.machine.rawBound L.machine.budget.numerics.sourceGuard
      U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum)
    (hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin)
    (retime : LeftOutsideRetiming P M movie V.center S.time.lo (max U.cutoff U.machine.terminalWidth))
    (build : V.ForwardOrdinaryCellBuilder pack stock) : Prepared.producesLeft L V pack := by
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hPark : 0 < S.recodingHeight := by
    rw [V.recoding, RealizedMovieSizing.collar]
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) U.early.slot_pos
  obtain ⟨F⟩ := S.exists_forwardEventChronology hLength
  let cap := ArrayBoundary.empty P movie U.scale
  let owner := forwardOwner pack
  let address := forwardAddress F
  have hStart : EndpointArrayPlacement.BeforeCell V.grid.room false L.ordinary.arrayGap 0 cap := by
    refine ⟨EndpointArrayPlacement.empty V.grid.room false L.ordinary.arrayGap, ?_⟩
    intro p hp
    exact (Finset.notMem_empty _ hp).elim
  let start : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
      (2 * K) L.D.ordinary.arrayBound cap 0 cap := CausalOrdinaryArrayState.start hStart
  obtain ⟨D, state, hInitial, hHistory⟩ := W.exists_ownedCausalForwardOrdinaryHalf V.localBank V.grid.room cap
    F address stock U.machine.terminalWidth L.machine.spatial.slack owner hLength hPark U.early.minimum B0 clearance
    V.geom V.separated V.charge (fun T hT => hM T hT movie) ⟨start⟩ (build F)
  let cert := fun k => ((hHistory k).1.2.2.1).some
  let bankCert := fun k => FixedBankCertificate.withLanes (L := V.localBank) V.bank rfl (cert k).bank
  have hEnd : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
      (2 * K) L.D.ordinary.arrayBound cap F.timeline.count (state F.timeline.count) := by
    by_cases h : F.timeline.count = 0
    · rw [h, hInitial]
      exact start
    · let last : Fin F.timeline.count := ⟨F.timeline.count - 1, by omega⟩
      have hLast : last.val + 1 = F.timeline.count := by dsimp only [last]; omega
      exact hLast ▸ ((hHistory last).1.2.2.2).some
  have hArrays : F.timeline.count * (2 * K) * L.D.ordinary.arrayBound ≤ (L.D.sizing R K).arrayCount K := by
    have h := Nat.mul_le_mul_right L.D.ordinary.arrayBound (Nat.mul_le_mul_right (2 * K) F.endpoint_count_le)
    exact (by simpa only [ActualOutsideMovieScalars.eventSlots, ActualDirectionalCountedSources.sizing, Nat.mul_assoc] using h : _ ≤
      ActualOutsideMovieScalars.eventSlots K * (L.D.sizing R K).ordinaryArrays).trans
      (Nat.le_add_left _ _)
  have hSources : Fintype.card (Key D) ≤ (L.D.sizing R K).bankCount U.early K := by
    rw [← (L.D.sizing R K).bankCount_exact U.early K]
    exact Fintype.card_le_of_injective _ (FixedBankCertificate.familyKey bankCert).injective
  have hOwners : Finset.univ.biUnion (fun k : Fin F.timeline.count => (F.tag k.val).elim ∅ owner) = pack.forwardRegion := by
    ext u
    have h := Finset.ext_iff.mp (F.channelOwner_union owner) u
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, InwardRunPackets.forwardRegion, owner, forwardOwner] using h
  have hFinish : V.time.right.lower ≤ A.upper movie := by
    have h := V.center_right
    have he := S.rightHeight_end
    have hn : (0 : ℤ) ≤ (S.rightHeight : ℤ) := Int.natCast_nonneg _
    omega
  obtain ⟨left, hAddress, _⟩ := W.exists_actualLeftOutsideData_from_ownedCells V.bank V.center V.grid.room hP hM
    F D bankCert state hInitial hEnd L.ordinary_room_gap hArrays hSources (fun k => (hHistory k).2)
    pack.forwardRegion (fun k => (F.tag k.val).elim ∅ owner) (fun k => (cert k).ownership) hOwners
    (fun p => hStock _ ((cert p.1).originalStock p.2)) (fun p => (cert p.1).parkedArrival p.2)
    (fun p => ⟨((cert p.1).parkedWidth p.2).1, ((cert p.1).parkedWidth p.2).2.le.trans U.raw_terminal⟩)
    V.center_count V.center_left V.center_left_phase hFinish
    (fun p k hk => ((cert p.1).parkedWidth p.2).2.le.trans ((le_max_right _ _).trans (V.center_width k hk)))
    hMargin U.bottom_period V.bootstrap retime
  refine ⟨Key D, inferInstance, left, fun p => ?_⟩
  rw [hAddress]
  exact ⟨_, rfl⟩

end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesLeft_of_forwardOrdinaryCells_p2mProof_1fcc29e37a6f := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.producesLeft_of_forwardOrdinaryCells_p2mProof_1fcc29e37a6f
