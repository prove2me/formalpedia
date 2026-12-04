-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive.of_streamless_birth_and_wait
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:44:59.25165+00:00
-- url     : https://prove2.me/submissions/54044c67-af2f-4b1e-abf7-485f479cdf43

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_5a.hex_27.Thm_ContinuousRectangleTilings_ProjectedArray_RightEdgeStageSource_projected_seed
import Theorems.hex_dc.hex_ae.Thm_ContinuousRectangleTilings_ProjectedArray_PositiveArrayStage_keepStationaryArraysDuringBirth

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage





end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Restore the earlier arrays through a genuine birth and join the
adjacent parking; the right-edge seed comes from that same parking. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem of_birth_and_parking (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width) (hParkHeight : 0 < park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width) :
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let held := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask held →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ held)
      birth.lower birth.width →
    (∀ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers →
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) →
      (∀ p ∈ born.carriers, next.height p = born.height p) →
      ∃ parked : ArrayBoundary P movie scale, parked.PhaseMatched M next ∧
        PositiveArrayStage base parked parked parkMask park.lower park.width) →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro world birthMask parkMask held hDis hBirth hPark
  obtain ⟨L, next, hLeft, hKeys, hOld, hNew, hEvent⟩ :=
    PositiveArrayStage.keepStationaryArraysDuringBirth M hM stored born base birth.lower birth.width birthMask
      hScale hPeriod hBirthHeight hStored hBorn hDis hBirth
  obtain ⟨parked, hPhase, hParking⟩ := hPark next hKeys hOld hNew
  have hAt : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hEnd : park.lower + (park.width : ℤ) = (C.cell k.val).upper := by
    have h := park.width_cast
    omega
  have hParking' : PositiveArrayStage base parked parked parkMask
      (birth.lower + (birth.width : ℤ)) park.width := hAt.symm ▸ hParking
  have hJoin := hEvent.append hParking' hM hPeriod (ArrayBoundary.phaseMatched_symm hPhase)
  have hWidth : (C.cell k.val).width = birth.width + park.width := by
    apply Int.ofNat_inj.mp
    rw [(C.cell k.val).width_cast, Nat.cast_add, ← hEnd, ← hAt, ← hStart]
    ring
  have hMask : birthMask ∪ parkMask = world ∩ slit (base := base) (C := C) (movie := movie) k.val := by
    unfold slit
    dsimp only [birthMask, parkMask]
    rw [hWidth, ← hStart, ← (extrudedRegion_append movie base birth.lower birth.width park.width).2, hAt]
    exact (Finset.inter_union_distrib_left _ _ _).symm
  rw [hMask, hStart, ← hWidth] at hJoin
  refine ⟨next, hKeys, hOld, hNew, L, parked.shiftHeight birth.width, hLeft, hPhase.shiftHeight_left hPeriod,
    hJoin, .constant parked park.lower park.width hParkHeight hEnd hParking hPhase⟩

/-- A streamless birth still has its entire scheduled parking slab.
It is filled using the real final slice of the birth, with no moving slots. -/
theorem of_streamless_birth_and_wait_p2mProof_fbcc3b1cbcdd (physical : Finset (Site 4)) (prior : Finset (Site 3))
    (k : Fin C.count) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hParkPeriod : (M : ℕ) ∣ park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width)
    (remaining released : Finset (Site 3))
    (hRelease : released ⊆ base \ remaining)
    (hReleased : FiniteRegionTiling (deleteAxisPalette P movie) released) :
    let B := OutsideCellBatch.empty (movie := movie) (base := base) k
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let held := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask held →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ held)
      birth.lower birth.width →
    parkMask = extrudedRegion movie park.lower park.width remaining →
    maskedMovieSlice movie (park.lower - 1) world base = remaining ∪ released →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by
  intro B world birthMask parkMask held hClear hBirth hRead hLast
  apply of_birth_and_parking physical prior B stored born birth park hStart hBetween hFinish hScale hM
    hPeriod hBirthHeight hParkHeight hStored hBorn hClear hBirth
  intro next hKeys _ _
  have hSupport : next.footprintSupport = stored.footprintSupport ∪ born.footprintSupport := by
    unfold ArrayBoundary.footprintSupport
    rw [hKeys, Finset.union_biUnion]
    rfl
  have hBirthPos : 0 < birth.width := M.pos.trans_le hBirthHeight
  have hEndpoint : birth.lower + (birth.width : ℤ) = park.lower := by
    have h := birth.width_cast
    omega
  have hSource : RightEdgeStageSource M base world next park.lower :=
    .streamless_birth stored born birth.lower birth.width hBirthPos hEndpoint hBirth
      hStrict hStored hClear hSupport
  obtain ⟨hPhysical, hSafe, hPositive⟩ := hSource.projected_seed
  rw [hLast] at hPhysical hSafe hPositive
  have hRelease' : released ⊆ base \ (remaining ∪ next.footprintSupport) := by
    intro u hu
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp (hRelease hu)
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact ha h
    · exact (Finset.mem_sdiff.mp (hSafe h)).2 (Finset.mem_union_right _ hu)
  have hRest : base \ (remaining ∪ next.footprintSupport) =
      (base \ ((remaining ∪ released) ∪ next.footprintSupport)) ∪ released := by
    ext u
    have h := fun hr => Finset.mem_sdiff.mp (hRelease' (show u ∈ released from hr))
    simp only [Finset.mem_sdiff, Finset.mem_union] at h ⊢
    tauto
  have hDis : Disjoint (base \ ((remaining ∪ released) ∪ next.footprintSupport)) released := by
    apply Finset.disjoint_left.mpr
    intro u hu hr
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hr))
  have hRestPositive : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (remaining ∪ next.footprintSupport)) :=
    hRest.symm ▸ hPositive.union hReleased hDis
  let parked := next.periodicRepresentative M
  have hPhase : parked.PhaseMatched M next := ArrayBoundary.phaseMatched_symm (next.periodicRepresentative_phase M)
  refine ⟨parked, hPhase, ?_⟩
  change PositiveArrayStage base parked parked parkMask park.lower park.width
  rw [hRead]
  apply PositiveArrayStage.constantInventory_of_projected_tiling M parked base _ _ _ hM hParkPeriod
    (Finset.subset_union_left.trans hPhysical)
  · intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hParkHeight hParkPeriod), ?_⟩
    intro x hx
    have he : x ∈ parked.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    rw [hPhase.footprintSupport_eq] at he
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp (hSafe he)
    exact Finset.mem_sdiff.mpr ⟨hb, fun h => hn (Finset.mem_union_left _ h)⟩
  · simpa only [hPhase.footprintSupport_eq] using hRestPositive

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive.of_streamless_birth_and_wait_p2mProof_fbcc3b1cbcdd := @ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive.of_streamless_birth_and_wait_p2mProof_fbcc3b1cbcdd
