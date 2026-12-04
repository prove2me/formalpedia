-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_scheduledCapInputFootprints_of_geometry_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:10:46.755427+00:00
-- url     : https://prove2.me/submissions/630cfc0a-a821-4f7a-a639-180244c5047b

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
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns

/-! Fixed cap heights and their exact stationary physical slices. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings





private theorem mem_insertNth_box {B : HalfOpenLatticeBox 4} (movie : Fin 4) (z : ℤ) (u : Site 3) :
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u ∈ B.finsetCells ↔
      (B.lower movie ≤ z ∧ z < B.upper movie) ∧ u ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    refine ⟨by simpa only [Fin.insertNth_apply_same] using h movie, ?_⟩
    intro j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
  · rintro ⟨hz, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h k

/-- The exact physical cap cross-section follows from the full original
charge. It includes precisely the literal boundary-attached footprints. -/
theorem directionalCap_projected_neutral {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (holes : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M g₀ B₀ G : ℕ) (kind : ι → DirectionalHoleKind movie)
    (hGeom : ∀ p ∈ holes, DirectionalHoleAdmissible ambient (B p) movie M g₀ B₀ G (kind p))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)) = 0)
    (upper : Bool) (height : ℕ) (hHeight : height < g₀) (z : ℤ)
    (hInside : ambient.lower movie ≤ z ∧ z < ambient.upper movie)
    (hz : if upper then ambient.upper movie - (height : ℤ) ≤ z ∧ z < ambient.upper movie
      else ambient.lower movie ≤ z ∧ z < ambient.lower movie + (height : ℤ)) :
    let active := holes.filter fun p => if upper then (B p).upper movie = ambient.upper movie
      else (B p).lower movie = ambient.lower movie
    finiteRegionCharge (deleteAxisPalette P movie)
      ((projectedLatticeBox ambient movie).finsetCells \
        active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)) = 0 := by
  intro active
  let full := ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)
  have hEq : projectedRegionSlice movie z full = (projectedLatticeBox ambient movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells) := by
    ext u
    have hRead : Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u ∈ ambient.finsetCells ↔
        u ∈ (projectedLatticeBox ambient movie).finsetCells :=
      (mem_insertNth_box (B := ambient) movie z u).trans (and_iff_right hInside)
    simp only [full, mem_projectedRegionSlice, Finset.mem_sdiff, Finset.mem_biUnion, hRead,
      active, Finset.mem_filter]
    refine and_congr_right (fun _ => not_congr ?_)
    constructor
    · rintro ⟨p, hp, hu⟩
      obtain ⟨hTime, hu⟩ := (mem_insertNth_box (B := B p) movie z u).mp hu
      exact ⟨p, ⟨hp, ((hGeom p hp).cap_active_iff upper height hHeight z hz).mp hTime⟩, hu⟩
    · rintro ⟨p, ⟨hp, hTouch⟩, hu⟩
      exact ⟨p, hp, (mem_insertNth_box (B := B p) movie z u).mpr
        ⟨((hGeom p hp).cap_active_iff upper height hHeight z hz).mpr hTouch, hu⟩⟩
  rw [← hEq]
  exact finiteRegionCharge_projectedSlice_eq_zero P movie z full hZero

end ContinuousRectangleTilings

end

/-! A wrapper that meets an outer cap is stationary through the entire cap.
Its positive restoration takes place across the cap and event cut together. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings










/-- The projected charge of the cap is invariant under replacing any
physical run by its periodic wrapper. The other footprints can be
carried with identical before and after entries. -/
theorem charge_sdiff_projected_wrapperFamily {P : Finset (Box 3)} {ι : Type*}
    (base : Finset (Site 3)) (I : Finset ι) (F W : ι → Finset (Site 3))
    (hF : ∀ p ∈ I, F p ⊆ base) (hW : ∀ p ∈ I, W p ⊆ base)
    (hDisF : (I : Set ι).PairwiseDisjoint F) (hDisW : (I : Set ι).PairwiseDisjoint W)
    (hEach : ∀ p ∈ I, finiteRegionCharge P (W p) = finiteRegionCharge P (F p)) :
    finiteRegionCharge P (base \ I.biUnion W) = finiteRegionCharge P (base \ I.biUnion F) := by
  have hEqual : finiteRegionCharge P (I.biUnion W) = finiteRegionCharge P (I.biUnion F) := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hDisF, Finset.sum_biUnion hDisW]
    exact Finset.sum_congr rfl hEach
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hW),
    finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr hF), hEqual]

end ContinuousRectangleTilings

end

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings





namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}

theorem projected_nested (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    (projectedLatticeBox W movie).IsNestedIn (projectedLatticeBox A movie) :=
  fun j => R.in_ambient (movie.succAbove j)



/-- A requested short-axis gap is inherited after subtracting the
actual wrapper expansion. The long normal axis is deliberately absent
from this statement: its original fixed g0 gap is not promoted to G. -/
theorem projected_short_axis_gaps
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (hne : normal ≠ movie) {M g0 B0 G gap : ℕ}
    (hPhysical : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun normal hne))
    (hGap : gap + expansion ≤ G) (j : Fin 3) (hj : movie.succAbove j ≠ normal) :
    ((projectedLatticeBox W movie).lower j = (projectedLatticeBox A movie).lower j ∨
      (gap : ℤ) ≤ (projectedLatticeBox W movie).lower j - (projectedLatticeBox A movie).lower j) ∧
    ((projectedLatticeBox W movie).upper j = (projectedLatticeBox A movie).upper j ∨
      (gap : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox W movie).upper j) := by
  have hRaw := hPhysical.boundary_gaps (movie.succAbove j)
  simp only [DirectionalHoleKind.requiredGap, if_neg (Fin.succAbove_ne _ _), if_neg hj] at hRaw
  have hExpansion := R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
  have hNest := R.in_ambient (movie.succAbove j)
  have hContains := R.contains_hole (movie.succAbove j)
  have hGap' : (gap : ℤ) + (expansion : ℤ) ≤ (G : ℤ) := by exact_mod_cast hGap
  change (W.lower (movie.succAbove j) = A.lower (movie.succAbove j) ∨
      (gap : ℤ) ≤ W.lower (movie.succAbove j) - A.lower (movie.succAbove j)) ∧
    (W.upper (movie.succAbove j) = A.upper (movie.succAbove j) ∨
      (gap : ℤ) ≤ A.upper (movie.succAbove j) - W.upper (movie.succAbove j))
  constructor
  · rcases hRaw.1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hRaw.2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Extract the exact mixed projected cap inventory from its physical
slice and the complete scheduled wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace ContinuousRectangleTilings





theorem exists_scheduledCapInputFootprints_of_geometry_four_p2mProof_731e5815cc26 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (g0 B0 G bottom top expansion separation shortGap : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (hPhys : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    (hSepBudget : separation + 2 * expansion ≤ G) (hShortBudget : shortGap + expansion ≤ G)
    (upper : Bool) (height : ℕ) (hHeight : height < g0) (z : ℤ)
    (hInside : A.lower movie ≤ z ∧ z < A.upper movie)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    let J := physicalCapInventory I A B movie upper
    let ambient := projectedLatticeBox A movie
    ∃ Q : ι → HalfOpenLatticeBox 3, ∃ normal : ι → Fin 3,
      (∀ p ∈ J, (Q p).IsNestedIn ambient) ∧
      (∀ p ∈ J, ∀ j, (g0 : ℤ) ≤ (Q p).upper j - (Q p).lower j) ∧
      ((J : Set ι).Pairwise fun p q => (Q p).SeparatedBy (Q q) (separation : ℤ)) ∧
      finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ J.biUnion (fun p => (Q p).finsetCells)) = 0 ∧
      (∀ p ∈ J, (kind p).isBaseRun = false → Q p = projectedLatticeBox (B p) movie) ∧
      (∀ p (hpJ : p ∈ J) (hp : (kind p).isBaseRun = true), let r : PhysicalRunIndex I kind :=
          ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hpJ).1, hp⟩
        Q p = projectedLatticeBox (pack r).reserve movie ∧
        movie.succAbove (normal p) = (physicalRunAxis r).val ∧
        (∀ j, (M : ℤ) ∣ (Q p).upper j - (Q p).lower j) ∧
        (∀ j ≠ normal p, (Q p).upper j - (Q p).lower j ≤ (expansion : ℤ)) ∧
        ∀ j, let need : ℤ := ((if j = normal p then g0 else shortGap : ℕ) : ℤ)
          ((Q p).lower j = ambient.lower j ∨ need ≤ (Q p).lower j - ambient.lower j) ∧
          ((Q p).upper j = ambient.upper j ∨ need ≤ ambient.upper j - (Q p).upper j)) := by
  classical
  intro J ambient
  let W (p : ι) := if hp : p ∈ I ∧ (kind p).isBaseRun = true then (pack ⟨p, hp⟩).reserve else B p
  let Q (p : ι) := projectedLatticeBox (W p) movie
  let normal (p : ι) : Fin 3 := if hp : p ∈ I ∧ (kind p).isBaseRun = true then
     (Fin.exists_succAbove_eq (physicalRunAxis (⟨p, hp⟩ : PhysicalRunIndex I kind)).property).choose else 0
  have info (p : ι) (hp : p ∈ J) := (mem_physicalCapInventory I A B movie upper p).mp hp
  have hBN (p : ι) (hp : p ∈ I) : (projectedLatticeBox (B p) movie).IsNestedIn ambient :=
    fun j => (hPhys p hp).nested (movie.succAbove j)
  have hW (p : ι) (hp : p ∈ I) (hRun : (kind p).isBaseRun = true) :
      W p = (pack ⟨p, hp, hRun⟩).reserve := dif_pos ⟨hp, hRun⟩
  have hNo (p : ι) (h : (kind p).isBaseRun = false) : W p = B p := by
    simp [W, h]
  have hN (p : ι) (hp : p ∈ I) : (Q p).IsNestedIn ambient := by
    cases h : (kind p).isBaseRun
    · simpa only [Q, hNo p h] using hBN p hp
    · simpa only [Q, hW p hp h] using (pack ⟨p, hp, h⟩).geometry.projected_nested
  have hIn (p : ι) (hp : p ∈ I) :
      (projectedLatticeBox (B p) movie).IsNestedIn (Q p) := by
    cases h : (kind p).isBaseRun
    · rw [show Q p = projectedLatticeBox (B p) movie from congrArg (fun T => projectedLatticeBox T movie) (hNo p h)]
      exact fun j => ⟨le_rfl, (hBN p hp j).2.1, le_rfl⟩
    · rw [show Q p = projectedLatticeBox (pack ⟨p, hp, h⟩).reserve movie from
        congrArg (fun T => projectedLatticeBox T movie) (hW p hp h)]
      exact fun j => (pack ⟨p, hp, h⟩).geometry.contains_hole (movie.succAbove j)
  have hGrowth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (projectedLatticeBox (B p) movie).lower j - (Q p).lower j ≤ (expansion : ℤ) ∧
      (Q p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (expansion : ℤ) := by
    cases h : (kind p).isBaseRun
    · simp [Q, hNo p h]
    · simpa only [Q, hW p hp h] using
        (pack ⟨p, hp, h⟩).geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
  have hRawSep : (J : Set ι).Pairwise fun p q => (projectedLatticeBox (B p) movie).SeparatedBy
      (projectedLatticeBox (B q) movie) (G : ℤ) := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := hSep (info p hp).1 (info q hq).1 hne
    obtain he | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      have hPz := ((hPhys p (info p hp).1).cap_active_iff upper height hHeight z hz).mpr (info p hp).2
      have hQz := ((hPhys q (info q hq).1).cap_active_iff upper height hHeight z hz).mpr (info q hq).2
      have hG := Int.natCast_nonneg G
      rcases hj with h | h <;> omega
    · exact ⟨l, hj⟩
  have hGuard : (J : Set ι).Pairwise fun p q => (Q p).SeparatedBy (Q q) (separation : ℤ) := by
    intro p hp q hq hne
    have h := hRawSep hp hq hne
    have hGap : (separation : ℤ) + expansion + expansion ≤ G := by
      have hh := Int.ofNat_le.mpr hSepBudget
      push_cast at hh
      omega
    exact (h.lower_gap hGap).expanded_both (hGrowth p (info p hp).1) (hGrowth q (info q hq).1)
  let palette := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hPM (R : Box 3) (hR : R ∈ palette) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have dir (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) :
      movie.succAbove (normal p) = (physicalRunAxis (⟨p, hp, hr⟩ : PhysicalRunIndex I kind)).val := by
    have h := (Fin.exists_succAbove_eq
      (physicalRunAxis (⟨p, hp, hr⟩ : PhysicalRunIndex I kind)).property).choose_spec
    simpa only [normal, dif_pos (And.intro hp hr)] using h
  have hEach (p : ι) (hp : p ∈ J) : finiteRegionCharge palette (Q p).finsetCells =
      finiteRegionCharge palette (projectedLatticeBox (B p) movie).finsetCells := by
    have hpI := (info p hp).1
    cases h : (kind p).isBaseRun
    · simp only [Q, hNo p h]
    · let r : PhysicalRunIndex I kind := ⟨p, hpI, h⟩
      have hpGeo := hPhys p hpI
      have hk := physicalRunAxis_kind r
      change kind p = _ at hk
      rw [hk] at hpGeo
      have hRawZero := (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hPM
        (projectedLatticeBox (B p) movie) (fun j => (hBN p hpI j).2.1) (normal p)
        (by
          have hr := hpGeo.side_condition.1
          change (M : ℤ) ∣ (B p).upper (movie.succAbove (normal p)) -
            (B p).lower (movie.succAbove (normal p))
          rw [dir p hpI h]
          exact hr)
      change finiteRegionCharge palette _ = 0 at hRawZero
      rw [hRawZero]
      simpa only [Q, hW p hpI h] using (pack r).projected_neutral hP hM
  have hCharge := directionalCap_projected_neutral A I B movie M g0 B0 G kind hPhys hZero
    upper height hHeight z hInside hz
  have hEq := charge_sdiff_projected_wrapperFamily ambient.finsetCells J
    (fun p => (projectedLatticeBox (B p) movie).finsetCells) (fun p => (Q p).finsetCells)
    (fun p hp => (hBN p (info p hp).1).finsetCells_subset)
    (fun p hp => (hN p (info p hp).1).finsetCells_subset)
    (fun _ hp _ hq hn => (hRawSep hp hq hn).disjoint_finsetCells (Int.natCast_nonneg G))
    (fun _ hp _ hq hn => (hGuard hp hq hn).disjoint_finsetCells (Int.natCast_nonneg separation)) hEach
  refine ⟨Q, normal, (fun p hp => hN p (info p hp).1), ?_, hGuard, hEq.trans hCharge,
    (fun p _ h => congrArg (fun T => projectedLatticeBox T movie) (hNo p h)), ?_⟩
  · intro p hp j
    have hh := (hPhys p (info p hp).1).minimum_width (movie.succAbove j)
    have ⟨hl, _, hu⟩ := hIn p (info p hp).1 j
    change (g0 : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j -
      (projectedLatticeBox (B p) movie).lower j at hh
    omega
  · intro p hp hr r
    have hQ : Q p = projectedLatticeBox (pack r).reserve movie := by
      exact congrArg (fun T => projectedLatticeBox T movie) (hW p (info p hp).1 hr)
    have hn := dir p (info p hp).1 hr
    have hpGeo := hPhys p (info p hp).1
    have hk := physicalRunAxis_kind r
    change kind p = _ at hk
    rw [hk] at hpGeo
    refine ⟨hQ, hn, ?_, ?_, ?_⟩
    · intro j
      rw [hQ]
      exact (pack r).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)
    · intro j hj
      rw [hQ]
      exact (pack r).geometry.transverse_width (movie.succAbove j) (Fin.succAbove_ne _ _)
        (fun e => hj (Fin.succAbove_right_injective (e.trans hn.symm)))
    · intro j need
      by_cases hj : j = normal p
      · subst j
        have h := hpGeo.boundary_gaps (physicalRunAxis r).val
        simp only [DirectionalHoleKind.requiredGap, if_neg (physicalRunAxis r).property] at h
        have hN := (pack r).geometry.normal_exact
        have hn' : movie.succAbove (normal p) = (physicalRunAxis r).val := hn
        have hNeed : need = (g0 : ℤ) := by simp [need]
        rw [hQ]
        change (((pack r).reserve.lower (movie.succAbove (normal p)) = A.lower (movie.succAbove (normal p))) ∨
            need ≤ (pack r).reserve.lower (movie.succAbove (normal p)) - A.lower (movie.succAbove (normal p))) ∧
          (((pack r).reserve.upper (movie.succAbove (normal p)) = A.upper (movie.succAbove (normal p))) ∨
            need ≤ A.upper (movie.succAbove (normal p)) - (pack r).reserve.upper (movie.succAbove (normal p)))
        rw [hn', hN.1, hN.2, hNeed]
        simpa using h
      · rw [hQ]
        have h := (pack r).geometry.projected_short_axis_gaps (physicalRunAxis r).property hpGeo
          hShortBudget j (fun e => hj (Fin.succAbove_right_injective (e.trans hn.symm)))
        simpa only [need, if_neg hj] using h



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_scheduledCapInputFootprints_of_geometry_four_p2mProof_731e5815cc26 := @ContinuousRectangleTilings.exists_scheduledCapInputFootprints_of_geometry_four_p2mProof_731e5815cc26
