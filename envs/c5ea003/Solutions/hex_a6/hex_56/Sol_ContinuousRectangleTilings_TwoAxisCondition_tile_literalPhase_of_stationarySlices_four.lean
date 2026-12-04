-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.tile_literalPhase_of_stationarySlices_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:22:54.171177+00:00
-- url     : https://prove2.me/submissions/b534730e-ef3f-4850-a0df-5b925fa92fb2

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_84.hex_62.Thm_ContinuousRectangleTilings_TwoAxisCondition_commonTransport_phaseStrip_positive
import Theorems.hex_3a.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_phaseProjectedStationary_domain_readback_four

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic





end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! Read physical movie columns along the normal of a central phase strip. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem mem_phaseNormalClip {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (a b : ℤ) (u : Site d) :
    u ∈ (phaseNormalClip B i a b).finsetCells ↔
      u ∈ B.finsetCells ∧ a ≤ u i ∧ u i < b := by
  have hB : u ∈ B.finsetCells ↔ B.lower i ≤ u i ∧ u i < B.upper i ∧
      ∀ j ≠ i, B.lower j ≤ u j ∧ u j < B.upper j := by
    simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) u
  rw [phaseNormalClip, B.mem_axisSlab_finsetCells, hB]
  constructor
  · rintro ⟨hl, hr, hBase⟩
    exact ⟨⟨(le_max_right _ _).trans hl, hr.trans_le (min_le_right _ _), hBase⟩,
      (le_max_left _ _).trans hl, hr.trans_le (min_le_left _ _)⟩
  · rintro ⟨⟨hl, hr, hBase⟩, ha, hb⟩
    exact ⟨max_le ha hl, lt_min hb hr, hBase⟩

/-- The original stationary boxes may touch at entire faces. Cutting out
the central interval keeps exactly all portions in that interval. -/
theorem phaseNormalClip_biUnion {d : ℕ} {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox d)
    (i : Fin d) (a b : ℤ) :
    (I.biUnion fun p => (phaseNormalClip (B p) i a b).finsetCells) =
      (I.biUnion fun p => (B p).finsetCells).filter (fun u => a ≤ u i ∧ u i < b) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_phaseNormalClip]
  constructor
  · rintro ⟨p, hp, hu, hA, hB⟩
    exact ⟨⟨p, hp, hu⟩, hA, hB⟩
  · rintro ⟨⟨p, hp, hu⟩, hA, hB⟩
    exact ⟨p, hp, hu, hA, hB⟩

/-- A full movie-period prism, read in a different normal direction,
is a literal stationary carrier with a projected periodic side. -/
theorem phaseNormalClip_movieCell_readback (movie i : Fin 4) (hne : i ≠ movie)
    (time : ℤ) (height M : ℕ) (hM : M ∣ height) (C : HalfOpenLatticeBox 3) (a b : ℤ) :
    let B := extrudedBox movie time height C
    let E := phaseNormalClip B i a b
    let lo := max a (B.lower i)
    let hi := min b (B.upper i)
    let width := (hi - lo).toNat
    let base := projectedLatticeBox E i
    lo ≤ hi →
    E.finsetCells = extrudedRegion i lo width base.finsetCells ∧
    lo + (width : ℤ) = hi ∧
    ∃ j, (M : ℤ) ∣ base.upper j - base.lower j := by
  intro B E lo hi width base hOrder
  have hCast : (width : ℤ) = hi - lo := Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)
  have hLength : lo + (width : ℤ) = hi := by omega
  have hLow : E.lower i = lo := Function.update_self _ _ _
  have hHigh : E.upper i = lo + (width : ℤ) := by
    rw [hLength]
    exact Function.update_self _ _ _
  have hE := extrudedBox_projected_eq_of_normal_endpoints E i lo width hLow hHigh
  refine ⟨?_, hLength, ?_⟩
  · rw [extrudedRegion_box, hE]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    refine ⟨j, ?_⟩
    change (M : ℤ) ∣ E.upper (i.succAbove j) - E.lower (i.succAbove j)
    rw [hj]
    change (M : ℤ) ∣ Function.update B.upper i hi movie - Function.update B.lower i lo movie
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm]
    simp only [B, extrudedBox_normal_upper, extrudedBox_normal_lower, add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hM

end ContinuousRectangleTilings

end

/-! Literal carrier readback for an assembled phase collector. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- All phase-aligned old cells are read on their exact clipped
supports. This includes whole physical rooms crossing a cap cut. -/
theorem phaseNormalClip_stationaryFamily {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 3) (movie i : Fin 4) (hne : i ≠ movie)
    (time : ℤ) (height M : ℕ) (hM : M ∣ height) (start finish : ℤ) :
    let C (p : ι) := extrudedBox movie time height (B p)
    let lo (p : ι) := max start ((C p).lower i)
    let hi (p : ι) := min finish ((C p).upper i)
    let active := I.filter (fun p => lo p ≤ hi p)
    let width (p : ι) := (hi p - lo p).toNat
    let base (p : ι) := projectedLatticeBox (phaseNormalClip (C p) i start finish) i
    (∀ p ∈ active, lo p + (width p : ℤ) = hi p ∧
      ∃ j, (M : ℤ) ∣ (base p).upper j - (base p).lower j) ∧
    (∀ p ∈ active, extrudedRegion i (lo p) (width p) (base p).finsetCells =
      (phaseNormalClip (C p) i start finish).finsetCells) ∧
    (active.biUnion fun p => extrudedRegion i (lo p) (width p) (base p).finsetCells) =
      (I.biUnion fun p => (C p).finsetCells).filter (fun u => start ≤ u i ∧ u i < finish) := by
  classical
  intro C lo hi active width base
  have h (p : ι) (hp : p ∈ active) :=
    phaseNormalClip_movieCell_readback movie i hne time height M hM (B p) start finish (Finset.mem_filter.mp hp).2
  have hCells (p : ι) (hp : p ∈ active) : extrudedRegion i (lo p) (width p) (base p).finsetCells =
      (phaseNormalClip (C p) i start finish).finsetCells := (h p hp).1.symm
  refine ⟨fun p hp => (h p hp).2, hCells, ?_⟩
  rw [Finset.biUnion_congr rfl hCells, ← phaseNormalClip_biUnion I C i start finish]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1, hu⟩
  · rintro ⟨p, hp, hu⟩
    have hNorm := (mem_phaseNormalClip (C p) i start finish u).mp hu
    have hC := ((C p).mem_finsetCells_iff u).mp hNorm.1 i
    have hlo : lo p ≤ u i := max_le hNorm.2.1 hC.1
    have hhi : u i < hi p := lt_min hNorm.2.2 hC.2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hlo.trans hhi.le⟩, hu⟩



end ContinuousRectangleTilings

end

/-! Assemble an exact four-dimensional phase from its actual projected
regions. The old movie products and the terminal clips keep their cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4250000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.tile_literalPhase_of_stationarySlices_four_p2mProof_3f83b7d50fce
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (n : ℕ)
    (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (S : Finset κ) (clip : κ → PeriodicMovieClip M movie) :
    let target := movie.succAbove axis
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let removed := I.biUnion fun p => (C p).finsetCells
    let old := extrudedRegion movie time height removed
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let oldAt (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ upper p
    let terminalAt (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let free (k : ℕ) := (projectedLatticeBox ambient target).finsetCells \ (oldAt k).biUnion (fun p => (projected p).finsetCells)
    let ports (k : ℕ) := (terminalAt k).biUnion (fun p => (clip p).crossSection)
    (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)] ∧ upper p ≡ start [ZMOD (M : ℤ)]) →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ removed) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k)) →
    FiniteRegionTiling P
      (extrudedRegion target start (n * (M : ℕ)) (projectedLatticeBox ambient target).finsetCells \
        ((old.filter fun u => start ≤ u target ∧ u target < finish) ∪ terminal)) := by
  classical
  intro target finish ambient lifted lower upper projected removed old group terminal z oldAt terminalAt free ports
    hAligned hApart hZero hFit hFill
  have hBaseAlign (p : ι) (hp : p ∈ I) :
      max start ((C p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
        min finish ((C p).upper axis) ≡ start [ZMOD (M : ℤ)] := by
    simpa only [lower, upper, lifted, target, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
      using hAligned p hp
  have hT : target ≠ movie := Fin.succAbove_ne _ _
  let J := I.filter fun p => lower p ≤ upper p
  let width (p : ι) := (upper p - lower p).toNat
  obtain ⟨hWidth, _, hRead⟩ :=
    phaseNormalClip_stationaryFamily I C movie target hT time height M hHeight start finish
  change (∀ p ∈ J, lower p + (width p : ℤ) = upper p ∧
    ∃ j, (M : ℤ) ∣ (projected p).upper j - (projected p).lower j) at hWidth
  change
    (J.biUnion fun p => extrudedRegion target (lower p) (width p) (projected p).finsetCells) =
      (I.biUnion fun p => (lifted p).finsetCells).filter (fun u => start ≤ u target ∧ u target < finish) at hRead
  have hLifted : (I.biUnion fun p => (lifted p).finsetCells) = old := by
    simp only [lifted, ← extrudedRegion_box, old, removed, extrudedRegion_biUnion]
  rw [hLifted] at hRead
  have hWindow (k : ℕ) (hk : k < n) : start ≤ z k ∧ z k < finish := by
    have hlo := Int.natCast_nonneg (k * (M : ℕ))
    have hlt : k * (M : ℕ) < n * (M : ℕ) := Nat.mul_lt_mul_of_pos_right hk M.pos
    have hlt' : ((k * (M : ℕ) : ℕ) : ℤ) < ((n * (M : ℕ) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
    dsimp only [z, finish]
    omega
  have hLevel (k : ℕ) : z k ≡ start [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ ((k * (M : ℕ) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
    simpa only [z, add_zero] using (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hDom (k : ℕ) (hk : k < n) :
      projectedRegionSlice target (z k) (extrudedRegion movie time height (A.finsetCells \ removed)) = free k ∧
        finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k) = 0 :=
    hP.phaseProjectedStationary_domain_readback_four M hM I C A movie axis time height hHeight
      start finish start (z k) hStart hFinish (hWindow k hk) (hLevel k) hBaseAlign
  have hFitAt (k : ℕ) (hk : k < n) : ports k ⊆ free k := by
    intro v hv
    rw [← (hDom k hk).1]
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hg, hl, hu⟩ := Finset.mem_filter.mp hp
    have ht : (clip p).axis = target := (Finset.mem_filter.mp hg).2.1
    apply (mem_projectedRegionSlice _ _ _ _).mpr
    apply hFit
    refine Finset.mem_biUnion.mpr ⟨p, hg, ?_⟩
    rw [← (clip p).normalReadback]
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) target (z k) v
    change u ∈ extrudedRegion (clip p).axis (clip p).normalStart (clip p).normalLength (clip p).crossSection
    rw [ht, mem_extrudedRegion]
    simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hl (And.intro hu hv)
  have hActive (k : ℕ) : (J.filter fun p => lower p ≤ z k ∧
      z k + (M : ℤ) ≤ lower p + (width p : ℤ)) = oldAt k := by
    ext p
    simp only [Finset.mem_filter, oldAt]
    constructor
    · rintro ⟨hp, hl, hu⟩
      exact ⟨(Finset.mem_filter.mp hp).1, hl, ((hWidth p hp).1 ▸ hu)⟩
    · rintro ⟨hp, hl, hu⟩
      have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
      have hp' : p ∈ J := Finset.mem_filter.mpr ⟨hp, by omega⟩
      exact ⟨hp', hl, by rw [(hWidth p hp').1]; exact hu⟩
  have hTerminal :
      (group.biUnion fun p => extrudedRegion target (clip p).normalStart (clip p).normalLength (clip p).crossSection) = terminal := by
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [← (Finset.mem_filter.mp hp).2.1]
    exact (clip p).normalReadback
  have hChart := hP.commonTransport_phaseStrip_positive target (M : ℕ) n M.pos hM start
    (projectedLatticeBox ambient target).finsetCells J lower width (fun p => (projected p).finsetCells)
    (fun p hp => (hAligned p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => ((hWidth p hp).1).symm ▸ (hAligned p (Finset.mem_filter.mp hp).1).2)
    S (fun p => (clip p).axis) (fun p => (clip p).normalStart) (fun p => (clip p).normalLength)
    (fun p => (clip p).crossSection) (fun p _ => (clip p).normalLength_dvd)
    (by simpa only [PeriodicMovieClip.normalReadback] using hApart)
    (by simpa only [PeriodicMovieClip.normalReadback] using hZero)
  change
    (∀ k < n, ports k ⊆ (projectedLatticeBox ambient target).finsetCells \
      (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
        (fun p => (projected p).finsetCells)) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target)
      ((projectedLatticeBox ambient target).finsetCells \
        (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
          (fun p => (projected p).finsetCells)) = 0) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target)
      (((projectedLatticeBox ambient target).finsetCells \
        (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
          (fun p => (projected p).finsetCells)) \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target)
        (((projectedLatticeBox ambient target).finsetCells \
          (J.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ lower p + (width p : ℤ)).biUnion
            (fun p => (projected p).finsetCells)) \ ports k)) →
    FiniteRegionTiling P (extrudedRegion target start (n * (M : ℕ)) (projectedLatticeBox ambient target).finsetCells \
      ((J.biUnion fun p => extrudedRegion target (lower p) (width p) (projected p).finsetCells) ∪
        (group.biUnion fun p => extrudedRegion target (clip p).normalStart (clip p).normalLength (clip p).crossSection))) at hChart
  simp only [hActive, hRead, hTerminal] at hChart
  exact hChart hFitAt (fun k hk => (hDom k hk).2) hFill

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.tile_literalPhase_of_stationarySlices_four_p2mProof_3f83b7d50fce := @ContinuousRectangleTilings.TwoAxisCondition.tile_literalPhase_of_stationarySlices_four_p2mProof_3f83b7d50fce
