-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.exists_causalBackwardTail_of_actual_events
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:45:21.722346+00:00
-- url     : https://prove2.me/submissions/87e4044b-d160-4960-9101-17c9f967a783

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_d7.hex_4b.Def_RectangleTilingsMovieSubchronology
import Definitions.hex_68.hex_a4.Def_RectangleTilingsInitialParkedWorld
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Theorems.hex_5a.hex_27.Thm_ContinuousRectangleTilings_ProjectedArray_RightEdgeStageSource_projected_seed
import Theorems.hex_94.hex_80.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_backwardSuffix_gap_inventory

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

/-! Restrict the actual chronology on either side of its free cell. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)















theorem drop_cell (n : ℕ) (hn : n ≤ C.count) (k : ℕ) (hk : k < C.count - n) :
    (C.drop n hn).cell k = C.cell (n + k) := by
  apply EventInterval.ext
  · rw [(C.drop n hn).cell_lower hk, C.cell_lower (by omega)]
    rfl
  · rw [(C.drop n hn).cell_upper hk, C.cell_upper (by omega)]
    change C.cut (n + (k + 1)) = C.cut (n + k + 1)
    rw [Nat.add_assoc]







open ProjectedArray





end ContinuousRectangleTilings.LiteralMovieChronology

end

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

/-! A cap joined to its adjacent event has already processed a prefix
of the right-hand chronology. The remaining cells keep that exact
physical clock and use the preceding genuine parking seed. -/

set_option autoImplicit false
set_option maxHeartbeats 8400000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem exists_causalBackwardTail_of_actual_events_p2mProof_5c89b805abc3
    (F : S.BackwardEventChronology) (n : ℕ) (hn : n ≤ F.timeline.count)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) {scale : ℕ}
    (initial : ArrayBoundary P movie scale) (capWorld seedWorld : Finset (Site 4)) (capLanes : Finset (Site 3)) :
    let T := F.timeline
    let C := T.drop n hn
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    let tag (k : ℕ) := F.tag (n + k)
    (∀ (lo : ℤ) (height : ℕ), T.cut n ≤ lo → lo + (height : ℤ) ≤ -(S.time.lo + (length : ℤ)) →
      maskedMovieSlice movie (lo - 1) capWorld base = capLanes ∧
      capWorld ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height capLanes) →
    RightEdgeStageSource M base seedWorld initial (T.cut n) →
    maskedMovieSlice movie (T.cut n - 1) seedWorld base =
      maskedMovieSlice movie (T.cut n - 1) physical base →
    ∀ (batchGood : ∀ k : Fin C.count, OutsideCellBatch C movie base k → Prop)
      (stateGood : ℕ → ArrayBoundary P movie scale → Prop),
    stateGood 0 initial →
    (∀ k : Fin C.count, tag k.val = none → batchGood k (empty k)) →
    (∀ (k : Fin C.count) (held : ArrayBoundary P movie scale),
      tag k.val = none → stateGood k.val held → stateGood (k.val + 1) held) →
    let valid (k : Fin C.count) (D : OutsideCellBatch C movie base k) (after : ArrayBoundary P movie scale) :=
      (tag k.val = none → D.count = 0) ∧ D.StrictAtRight ∧ batchGood k D ∧ stateGood (k.val + 1) after
    (∀ (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)
      (state : ℕ → ArrayBoundary P movie scale) (k : Fin C.count) (c : ↥S.backwardEvents),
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
  intro T C base physical tag hCap hSeed hMatch batchGood stateGood hInitialGood hGapBatch hGapState valid buildEvent
  have hStationary (k : Fin C.count) (hGap : tag k.val = none) :
      physical ∩ slit (movie := movie) (base := base) (C := C) k.val =
        extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width
          (maskedMovieSlice movie ((C.cell k.val).lower - 1) physical base) := by
    have hCell := T.drop_cell n hn k.val k.isLt
    have hIndex : n + k.val < T.count := by have h := k.isLt; change k.val < T.count - n at h; omega
    obtain ⟨old, _, hSlice, hNative⟩ := W.backwardSuffix_gap_inventory F (n + k.val) hIndex hGap
      hLength hCollar minimum bound clearance hGeom hSep hZero
    let V := C.cell k.val
    let z := V.lower - 1
    have hEnd : V.lower + (V.width : ℤ) = V.upper := by have h := V.width_cast; omega
    obtain ⟨hCapSlice, hCapClip⟩ := hCap V.lower V.width (C.cell_bounds k.isLt).1
      (hEnd.symm ▸ (C.cell_bounds k.isLt).2)
    have hAt : maskedMovieSlice movie z physical base = old ∪ capLanes := by
      have hUnion : projectedRegionSlice movie z physical =
          projectedRegionSlice movie z (reflectRegion movie 0 W.wrappedPhysical) ∪
            projectedRegionSlice movie z capWorld := by
        ext u
        simp only [physical, mem_projectedRegionSlice, Finset.mem_union]
      unfold maskedMovieSlice
      rw [hUnion, Finset.union_inter_distrib_right]
      change maskedMovieSlice movie z (reflectRegion movie 0 W.wrappedPhysical) base ∪
        maskedMovieSlice movie z capWorld base = _
      rw [show z = (T.cell (n + k.val)).lower - 1 from congrArg (fun e => e.lower - 1) hCell, hSlice,
        ← hCell]
      exact congrArg (fun U => old ∪ U) hCapSlice
    change (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) ∩
        extrudedRegion movie V.lower V.width base =
      extrudedRegion movie V.lower V.width (maskedMovieSlice movie z physical base)
    rw [Finset.union_inter_distrib_right, hCapClip, hAt]
    have hNative' : reflectRegion movie 0 W.wrappedPhysical ∩ extrudedRegion movie V.lower V.width base =
        extrudedRegion movie V.lower V.width old := by
      have he : V = F.timeline.cell (n + k.val) := hCell
      rw [he]
      exact hNative
    rw [hNative']
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  refine OutsideCellBatch.exists_causalBatches_of_taggedEvents tag physical initial hM ?_ hStationary
    batchGood stateGood hInitialGood hGapBatch hGapState buildEvent
  intro k hk hGap
  have hStart : (C.cell k.val).lower = T.cut n := by
    rw [C.cell_lower k.isLt, hk, C.origin]
  have hFirstSeed : RightEdgeStageSource M base seedWorld initial (C.cell k.val).lower := hStart.symm ▸ hSeed
  apply CellPositive.wait k physical seedWorld ∅ initial hM hFirstSeed
  have hWorld : cellWorld physical ∅ (empty (movie := movie) (base := base) k) = physical := by
    unfold cellWorld
    change physical ∪ (extrudedRegion movie _ _ (∅ : Finset (Site 3)) ∪
      (Finset.univ : Finset (Fin 0)).biUnion _) = physical
    simp [extrudedRegion]
  rw [← hStart] at hMatch
  rw [hWorld, hStationary k hGap, hMatch]

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.exists_causalBackwardTail_of_actual_events_p2mProof_5c89b805abc3 := @ContinuousRectangleTilings.ScheduledMovieRealization.exists_causalBackwardTail_of_actual_events_p2mProof_5c89b805abc3
