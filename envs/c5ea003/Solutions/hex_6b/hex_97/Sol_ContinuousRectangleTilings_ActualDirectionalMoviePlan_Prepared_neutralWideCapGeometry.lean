-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.neutralWideCapGeometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:37.343472+00:00
-- url     : https://prove2.me/submissions/9d45d744-d289-4f11-8d4f-f03178c42dae

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_85.hex_83.Def_RectangleTilingsPreparedNeutralCapGeometry
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The next event's actual residue rooms have separate periodic envelopes
inside the shared machine, with a known count before any cap is compiled. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)



theorem room_inner_margin (tag : MovieEndpointTag M events) (j : Fin 3) :
    G.machine.lower j + (margin : ℤ) ≤ (G.room tag).lower j ∧
      (G.room tag).upper j + (margin : ℤ) ≤ G.machine.upper j := by
  by_cases hj : j = 0
  · subst j
    have h := G.strips tag 0 (arrayGridStrip G.machine 1 width (movieEndpointColumn tag).val) (Or.inr rfl)
    simpa only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)] using h
  · have h := G.strips tag j (arrayGridStrip G.machine 0 width (movieEndpointRow tag).val) (Or.inl rfl)
    simpa only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

theorem eventRoomEnvelope_geometry (event : Fin events) (reverse : Bool)
    (padding clearance : ℕ) (hGap : clearance + 2 * padding ≤ margin) :
    let room := G.room
    let E := G.eventRoomEnvelope event reverse padding
    (∀ r, (E r).IsNestedIn G.machine) ∧
    (∀ r j, (E r).upper j - (E r).lower j = ((side + 2 * padding : ℕ) : ℤ)) ∧
    Pairwise (fun r s => (E r).SeparatedBy (E s) (clearance : ℤ)) ∧
    (∀ tag, tag.1 ≠ some event → ∀ r, (room tag).SeparatedBy (E r) (clearance : ℤ)) := by
  intro room E
  have hPadding : padding ≤ margin := by omega
  have hGrow (r : Fin (M : ℕ)) (j : Fin 3) :
      (room (some event, reverse, r)).lower j - (E r).lower j ≤ (padding : ℤ) ∧
      (E r).upper j - (room (some event, reverse, r)).upper j ≤ (padding : ℤ) := by
    dsimp only [E, room, eventRoomEnvelope]
    constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r j
    have hW := G.room_inner_margin (some event, reverse, r) j
    have hN := G.roomNested (some event, reverse, r) j
    change G.machine.lower j ≤ (G.room (some event, reverse, r)).lower j - (padding : ℤ) ∧
      _ ∧ (G.room (some event, reverse, r)).upper j + (padding : ℤ) ≤ G.machine.upper j
    have hPad := Int.ofNat_le.mpr hPadding
    have hNonneg := Int.natCast_nonneg padding
    exact ⟨by omega, by change (G.room (some event, reverse, r)).lower j - _ ≤
      (G.room (some event, reverse, r)).upper j + _; omega, by omega⟩
  · intro r j
    change (room (some event, reverse, r)).upper j + (padding : ℤ) -
      ((room (some event, reverse, r)).lower j - (padding : ℤ)) = _
    have h := G.roomWidth (some event, reverse, r) j
    change (room (some event, reverse, r)).upper j - (room (some event, reverse, r)).lower j = _ at h
    push_cast
    omega
  · intro r s hrs
    have h := G.roomPair (show (some event, reverse, r) ≠ (some event, reverse, s) by
      intro he; exact hrs (congrArg (fun t : MovieEndpointTag M events => t.2.2) he))
    refine HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (padding : ℤ))
      (budgetC := (padding : ℤ)) (h.lower_gap ?_) (hGrow r) (hGrow s)
    exact_mod_cast (show clearance + padding + padding ≤ margin by omega)
  · intro tag hTag r
    have h := G.roomPair (show tag ≠ (some event, reverse, r) from fun he => hTag (congrArg Prod.fst he))
    refine HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0)
      (budgetC := (padding : ℤ)) (h.lower_gap ?_) (fun _ => by simp [room]) (hGrow r)
    simpa only [add_zero] using (show (clearance : ℤ) + (padding : ℤ) ≤ (margin : ℤ) by omega)





end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

/-! Read the neutral cap obstacles from the actual fixed bank, event
envelopes, and upper endpoint room. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization
open scoped Classical



namespace NeutralCapBoxGeometry

variable {M : ℕ+} {base X : HalfOpenLatticeBox 3} {reach minimumWidth : ℕ}
  (G : NeutralCapBoxGeometry M base X reach minimumWidth)

include G







end NeutralCapBoxGeometry

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)











theorem neutralWideCapGeometry_p2mProof_82b8ee9f2fad (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (reach gap minimumWidth : ℕ)
    (hBankMargin : reach + 1 ≤ L.machine.spatial.bankMargin)
    (hOuterMargin : reach + 1 ≤ L.machine.spatial.outerMargin)
    (hBankGap : gap ≤ L.machine.spatial.bankGap)
    (hRoomGap : gap + 2 * L.cap.eventPadding ≤ L.rooms.roomMarginNeed L.machine.arrayGap)
    (hMacroWidth : minimumWidth ≤ wideMacroSide (L := L))
    (hRoomWidth : minimumWidth ≤ L.machine.side)
    (hAmbient : ∀ j, (minimumWidth : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    V.NeutralWideCapGeometry event reach gap minimumWidth := by
  let base := projectedLatticeBox A movie
  let topTag := upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top
  have hBank (n : Fin 3) := V.macroBank.nested ((), n) (Finset.mem_univ ())
  have hNormal (n : Fin 3) : (V.wideMacro n).lower n = base.lower n ∧ (V.wideMacro n).upper n = base.upper n :=
    ⟨V.macroBank.normal_lower ((), n) (Finset.mem_univ ()), V.macroBank.normal_upper ((), n) (Finset.mem_univ ())⟩
  have hBankPer (n j : Fin 3) (hj : j ≠ n) : (M : ℤ) ∣ (V.wideMacro n).upper j - (V.wideMacro n).lower j := by
    have h := V.macroBank.transverse_phase ((), n) (Finset.mem_univ ()) j hj
    exact (Int.natCast_dvd_natCast.mpr (L.ordinary.hMeshM.trans L.bank_period_ordinary)).trans
      (Int.modEq_iff_dvd.mp (h.1.trans h.2.symm))
  have hBankTrans (n j : Fin 3) (hj : j ≠ n) :
      base.lower j + (L.machine.spatial.bankMargin : ℤ) ≤ (V.wideMacro n).lower j ∧
      (V.wideMacro n).upper j + (L.machine.spatial.bankMargin : ℤ) ≤ base.upper j :=
    V.macroBank.transverse_margin ((), n) (Finset.mem_univ ()) j hj
  have hBankStrict (n j : Fin 3) (hj : j ≠ n) : (V.wideMacro n).upper j - (V.wideMacro n).lower j + 2 * (reach : ℤ) < base.upper j - base.lower j := by
    have h := hBankTrans n j hj
    have hm := Int.ofNat_le.mpr hBankMargin
    push_cast at hm
    omega
  have hMacro (n : Fin 3) : NeutralCapBoxGeometry M base (V.wideMacro n) reach minimumWidth := by
    refine ⟨hBank n, ?_, ?_, ?_⟩
    · intro j
      by_cases he : j = n
      · subst j
        rw [(hNormal n).1, (hNormal n).2]
        exact hAmbient n
      · rw [V.macroBank.transverse_width ((), n) (Finset.mem_univ ()) j he]
        exact Int.ofNat_le.mpr hMacroWidth
    · intro j
      by_cases he : j = n
      · subst j
        exact ⟨Or.inl (hNormal n).1, Or.inl (hNormal n).2⟩
      · obtain ⟨ha, hb⟩ := hBankTrans n j he
        have hm : (reach : ℤ) ≤ L.machine.spatial.bankMargin := Int.ofNat_le.mpr ((Nat.le_succ _).trans hBankMargin)
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · let i := n.succAbove (0 : Fin 2)
      let j := n.succAbove (1 : Fin 2)
      have hi : i ≠ n := Fin.succAbove_ne _ _
      have hj : j ≠ n := Fin.succAbove_ne _ _
      exact ⟨i, j, (fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)),
        hBankPer n i hi, hBankPer n j hj, hBankStrict n i hi, hBankStrict n j hj⟩
  obtain ⟨hEventNest, hEventWidth, hEventPair, hRoomEvent⟩ := V.grid.eventRoomEnvelope_geometry event true L.cap.eventPadding gap hRoomGap
  have hEventPeriod (r : Fin (M : ℕ)) (j : Fin 3) :
      (M : ℤ) ∣ (V.wideEventEnvelope event r).upper j - (V.wideEventEnvelope event r).lower j := by
    rw [hEventWidth r j]
    exact Int.natCast_dvd_natCast.mpr (dvd_add L.machine.sidePeriod (L.capPaddingPeriod.trans (dvd_mul_left _ _)))
  have hTopPeriod (j : Fin 3) : (M : ℤ) ∣ V.wideCapRoom.upper j - V.wideCapRoom.lower j := by
    rw [V.grid.roomWidth topTag j]
    exact Int.natCast_dvd_natCast.mpr L.machine.sidePeriod
  have hInMachine (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn V.grid.machine)
      (hPer : ∀ j, (M : ℤ) ∣ X.upper j - X.lower j)
      (hWidth : ∀ j, (minimumWidth : ℤ) ≤ X.upper j - X.lower j) :
      NeutralCapBoxGeometry M base X reach minimumWidth := by
    have hMargin (j : Fin 3) : base.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ X.lower j ∧
          X.upper j + (L.machine.spatial.outerMargin : ℤ) ≤ base.upper j := by
      have h := V.grid.wall j
      have hn := hX j
      dsimp only [base]
      exact ⟨by omega, by omega⟩
    have hm := Int.ofNat_le.mpr hOuterMargin
    push_cast at hm
    refine ⟨fun j => ⟨(V.grid.nested j).1.trans (hX j).1, (hX j).2.1, (hX j).2.2.trans (V.grid.nested j).2.2⟩,
      hWidth, ?_, ⟨0, 1, by decide, hPer 0, hPer 1, ?_, ?_⟩⟩
    · intro j
      obtain ⟨ha, hb⟩ := hMargin j
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · have h := hMargin 0
      omega
    · have h := hMargin 1
      omega
  have hEvent (r : Fin (M : ℕ)) : NeutralCapBoxGeometry M base (V.wideEventEnvelope event r) reach minimumWidth :=
    hInMachine _ (hEventNest r) (hEventPeriod r) (fun j => by
      rw [hEventWidth r j]
      exact Int.ofNat_le.mpr (hRoomWidth.trans (Nat.le_add_right _ _)))
  have hCap : NeutralCapBoxGeometry M base V.wideCapRoom reach minimumWidth :=
    hInMachine _ (V.grid.roomNested topTag) hTopPeriod (fun j => by
      rw [V.grid.roomWidth topTag j]
      exact Int.ofNat_le.mpr hRoomWidth)
  have hMacroMachine (n : Fin 3) : (V.wideMacro n).SeparatedBy V.grid.machine (gap : ℤ) := by
    have h := V.macroBank.clears_obstacles ((), n) (Finset.mem_univ ()) (.inr ())
      (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()))
    exact h.lower_gap (Int.ofNat_le.mpr hBankGap)
  refine ⟨hMacro, hNormal, hBankPer, ?_, hEvent, hEventNest, hEventPeriod, hEventPair, hCap, hTopPeriod,
    hRoomEvent topTag (by simp [topTag, upperCapEndpointTag]), ?_, ?_⟩
  · intro n j hnj
    exact (V.macroBank.separated (Finset.mem_product.mpr ⟨Finset.mem_univ (), Finset.mem_univ n⟩)
      (Finset.mem_product.mpr ⟨Finset.mem_univ (), Finset.mem_univ j⟩) (fun h => hnj (congrArg Prod.snd h))).lower_gap
      (Int.ofNat_le.mpr hBankGap)
  · exact fun n r => ((hMacroMachine n).symm.mono_endpoints
      (fun j => ⟨(hEventNest r j).1, (hEventNest r j).2.2⟩)).symm
  · exact fun n => ((hMacroMachine n).symm.mono_endpoints
      (fun j => ⟨(V.grid.roomNested topTag j).1, (V.grid.roomNested topTag j).2.2⟩)).symm

end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.neutralWideCapGeometry_p2mProof_82b8ee9f2fad := @ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.neutralWideCapGeometry_p2mProof_82b8ee9f2fad
