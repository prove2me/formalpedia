-- Prove2me | Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
-- name    : RectangleTilingsEventRunWallAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:19.636798+00:00
-- url     : https://prove2.me/theorems/0a096874-08c9-5fc3-b9bb-f46155417972
-- title:
--   RectangleTilingsEventRunWallAtlas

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
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_28.hex_89.Def_RectangleTilingsActualRunStationaryGeometry
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace

/-! The actual assigned long runs have positive stationary enclosures on the event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

theorem ScheduledRunReserve.projected_separated_regular_in_band
    {A raw regular reserve : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {bottom top width clearance gap : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A raw reserve movie normal bottom top width band)
    (hr : raw.lower movie < raw.upper movie) (hm : regular.MeetsMovieBand movie band)
    (hWidth : band.width + bottom + top ≤ clearance) (hGap : gap + width ≤ clearance)
    (hs : raw.SeparatedBy regular (clearance : ℤ)) :
    (projectedLatticeBox reserve movie).SeparatedBy (projectedLatticeBox regular movie) (gap : ℤ) := by
  let lo := runBandLower A movie bottom band
  let hi := runBandUpper A movie top band
  have hBound : hi - lo ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top band).trans (Int.ofNat_le.mpr hWidth)
  have hR : lo ≤ raw.lower movie ∧ raw.lower movie < hi ∧ raw.lower movie ≤ raw.lower movie ∧
      raw.lower movie < raw.upper movie := by
    refine ⟨R.in_band.1.trans (R.contains_hole movie).1, ?_, le_rfl, hr⟩
    exact hr.trans_le ((R.contains_hole movie).2.2.trans R.in_band.2)
  obtain ⟨t, ht, hT⟩ := hm
  have hlo : lo ≤ band.lower := by unfold lo runBandLower; split <;> omega
  have hhi : band.upper ≤ hi := by unfold hi runBandUpper; split <;> omega
  have hS := hs.projected_of_shortMovieBand movie lo hi (raw.lower movie) t hBound hR
    ⟨hlo.trans ht.1, ht.2.trans_le hhi, hT⟩
  have hg : (gap : ℤ) + (width : ℤ) ≤ (clearance : ℤ) := by exact_mod_cast hGap
  have hz (j : Fin 3) : (projectedLatticeBox regular movie).lower j - (projectedLatticeBox regular movie).lower j ≤ 0 ∧
      (projectedLatticeBox regular movie).upper j - (projectedLatticeBox regular movie).upper j ≤ 0 := by simp
  have hsmall : (projectedLatticeBox raw movie).SeparatedBy (projectedLatticeBox regular movie)
      ((gap : ℤ) + (width : ℤ) + 0) := by
    simpa only [add_zero] using hS.lower_gap hg
  exact hsmall.of_bounded_expansions
    (fun j => R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)) hz

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

def eventAssignedRuns (_W : ScheduledMovieRealization S)
    (C : Finset (PhysicalMovieEvent ι)) : Finset (PhysicalRunIndex I kind) :=
  (physicalRunInventory I kind).filter fun r => S.assign r = C

theorem eventAssignedRuns_card_le (C : Finset (PhysicalMovieEvent ι)) :
    (W.eventAssignedRuns C).card ≤ I.card := by
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun r _ => r.property.1) (fun _ _ _ _ h => Subtype.ext h)

def eventRunBase (r : PhysicalRunIndex I kind) : HalfOpenLatticeBox 3 :=
  projectedLatticeBox (W.runFootprint r).reserve movie

theorem eventAssignedRuns_masks (C : Finset (PhysicalMovieEvent ι)) :
    (Finset.univ.biUnion fun p : ↥(W.eventAssignedRuns C) => (W.eventRunBase p.val).finsetCells) =
      W.eventRunStationary C := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, eventRunStationary]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, p.property, hp⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨⟨p, hp⟩, hx⟩

/-- Produce every actual stationary enclosure and preserve the exact projected
run reservation. The remaining wall-phase cuts belong to the same atlas as
the native rooms and the regular comb. -/
theorem _root_.ContinuousRectangleTilings.TwoAxisCondition.exists_eventRunWallAtlas_three
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (C : Finset (PhysicalMovieEvent ι)) (sub : EventInterval)
      (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
      (minimum bound clearance mesh fat reach nativeGap : ℕ),
    let base := projectedLatticeBox A movie
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let V := ↥(regularPhysicalMovieBandInventory I B movie kind sub)
    let runs := ↥(W.eventAssignedRuns C)
    ∀ A₀ : WallPhaseAtlas base 0 mesh M fat reach,
    threshold ≤ minimum → threshold ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
    W.expansion + threshold ≤ reach →
    max threshold (4 * mesh) + W.expansion ≤ clearance →
    (S.band C).width + bottom + top ≤ clearance →
    1 + grow + grow + W.expansion + W.expansion ≤ clearance →
    nativeGap + grow + W.expansion ≤ clearance →
    (∀ j, ((W.expansion : ℕ) : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    (∀ r ∈ I, DirectionalHoleAdmissible A (B r) movie M minimum bound clearance (kind r)) →
    ((I : Set ι).Pairwise fun r s => (B r).SeparatedBy (B s) (clearance : ℤ)) →
    ∃ (own : runs → Fin 3) (E : runs → HalfOpenLatticeBox 3),
      (∀ r, (W.eventRunBase r.val).IsNestedIn (E r) ∧ (E r).IsNestedIn base ∧
        ProjectedRodExterior.NonspanningTwo base (E r)) ∧
      (∀ r j, A₀.Cut j ((E r).lower j) ∧ A₀.Cut j ((E r).upper j)) ∧
      (∀ r j, (W.eventRunBase r.val).lower j - (E r).lower j ≤ (grow : ℤ) ∧
        (E r).upper j - (W.eventRunBase r.val).upper j ≤ (grow : ℤ)) ∧
      (∀ r j, j ≠ own r → (paletteHalo (E r) 1).upper j - (paletteHalo (E r) 1).lower j ≤
        (W.expansion : ℤ) + 2 * (grow : ℤ) + 2) ∧
      (Pairwise fun r s => (E r).SeparatedBy (E s) 1) ∧
      (∀ (v : V) r, (projectedLatticeBox (B v.val) movie).SeparatedBy (E r) (nativeGap : ℤ)) ∧
      (∀ r, FiniteRegionTiling (deleteAxisPalette P movie) ((E r).finsetCells \ (W.eventRunBase r.val).finsetCells)) := by
  classical
  obtain ⟨threshold, hThreshold, build⟩ := (hP.deleteAxisPalette movie).exists_wallPhaseStationaryEnclosure_three
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM ι inst A I B kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W C sub hSub minimum bound clearance mesh fat reach nativeGap base grow V runs A₀
    hMin hMesh hFat hMP hReach hClear hBand hPairs hRN hAmbient hGeom hSep
  let own (r : runs) : Fin 3 := (Fin.exists_succAbove_eq (physicalRunAxis r.val).property).choose
  have hOwn (r : runs) : movie.succAbove (own r) = (physicalRunAxis r.val).val :=
    (Fin.exists_succAbove_eq (physicalRunAxis r.val).property).choose_spec
  let helper (r : runs) : Fin 3 := (own r).succAbove (0 : Fin 2)
  have hSides (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) : (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
    exact hM R hR (movie.succAbove j)
  have solve (r : runs) := by
    have hRaw := hGeom r.val.val r.val.property.1
    rw [physicalRunAxis_kind r.val] at hRaw
    obtain ⟨hNest, hWidths, hLo, hHi, hShort, hHelpLo, hHelpHi⟩ :=
      (W.runFootprint r.val).projected_stationary_geometry (own r) (hOwn r) minimum bound clearance mesh threshold
        hMin hClear hRaw
    exact build A₀ hSides (W.eventRunBase r.val) W.expansion (own r) (helper r)
      (Fin.succAbove_ne _ _) hMesh hFat hMP hReach hNest hWidths hLo hHi hShort
      (fun j _ => hAmbient j) (hHelpLo _ (Fin.succAbove_ne _ _)) (hHelpHi _ (Fin.succAbove_ne _ _))
      ((W.runFootprint r.val).projected_neutral hP hM)
  choose E hE using solve
  have hStep (r : runs) := (hE r).2.2.2.2.1
  have owner (r : runs) : S.assign r.val = C := (Finset.mem_filter.mp r.property).2
  have geometry (r : runs) : ScheduledRunReserve A (B r.val.val) (W.runFootprint r.val).reserve
      movie (physicalRunAxis r.val).val bottom top W.expansion (S.band C) :=
    (congrArg (fun b => ScheduledRunReserve A (B r.val.val) (W.runFootprint r.val).reserve
      movie (physicalRunAxis r.val).val bottom top W.expansion b)
      (congrArg S.band (owner r))).mp (W.runFootprint r.val).geometry
  have hPosTime (r : runs) : (B r.val.val).lower movie < (B r.val.val).upper movie := by
    have h := (hGeom r.val.val r.val.property.1).minimum_width movie
    have hp := Int.natCast_pos.mpr (hThreshold.trans_le hMin)
    omega
  refine ⟨own, E, fun r => ⟨(hE r).1, (hE r).2.1, (hE r).2.2.1⟩,
    fun r => (hE r).2.2.2.1, hStep, ?_, ?_, ?_, fun r => (hE r).2.2.2.2.2.2⟩
  · intro r j hj
    have h := (hE r).2.2.2.2.2.1 j hj
    change (E r).upper j + 1 - ((E r).lower j - 1) ≤ _
    omega
  · intro r s hn
    have hp : r.val.val ≠ s.val.val := fun h => hn (Subtype.ext (Subtype.ext h))
    have hm := (geometry r).projected_separated_sameBand (geometry s) (margin := 1 + grow + grow)
      (hPosTime r) (hPosTime s) hBand hPairs
      (hSep r.val.property.1 s.val.property.1 hp)
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions _ (hStep r) (hStep s)
    simpa only [Nat.cast_add, Nat.cast_one] using hm
  · intro v r
    obtain ⟨⟨hvI, t, ht, hT⟩, hvKind⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind sub v.val).mp v.property
    have hp : r.val.val ≠ v.val := by
      intro h
      have hKind := r.val.property.2
      rw [h, hvKind] at hKind
      contradiction
    have hm := (geometry r).projected_separated_regular_in_band (gap := nativeGap + grow) (hPosTime r)
      ⟨t, ⟨hSub.1.trans ht.1, ht.2.trans_le hSub.2⟩, hT⟩ hBand hRN
      (hSep r.val.property.1 hvI hp)
    have hz (j : Fin 3) : (projectedLatticeBox (B v.val) movie).lower j -
        (projectedLatticeBox (B v.val) movie).lower j ≤ (0 : ℤ) ∧
        (projectedLatticeBox (B v.val) movie).upper j -
        (projectedLatticeBox (B v.val) movie).upper j ≤ (0 : ℤ) := by simp
    have hsmall : (W.eventRunBase r.val).SeparatedBy (projectedLatticeBox (B v.val) movie)
        ((nativeGap : ℤ) + (grow : ℤ) + 0) := by
      simpa only [Nat.cast_add, add_zero] using hm
    obtain ⟨j, hj⟩ := hsmall.of_bounded_expansions (hStep r) hz
    exact ⟨j, hj.symm⟩

end ScheduledMovieRealization
end ContinuousRectangleTilings


