-- Prove2me | solution 1 for ContinuousRectangleTilings.nativeFirst_phaseSlice_to_moviePrisms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:07:59.790794+00:00
-- url     : https://prove2.me/submissions/1200c371-d5ef-40e6-89c6-064981695283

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_8a.hex_28.Def_RectangleTilingsPrivateWrapperSliceExterior
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes











theorem line_source_mem {d : ℕ} (p q : Site d) : p ∈ (lineBox p q).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  have hm := le_max_left (p j) (q j)
  exact ⟨min_le_left _ _, by change p j < max (p j) (q j) + 1; omega⟩

theorem line_target_mem {d : ℕ} (p q : Site d) : q ∈ (lineBox p q).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  have hm := le_max_right (p j) (q j)
  exact ⟨min_le_right _ _, by change q j < max (p j) (q j) + 1; omega⟩

































end ContinuousRectangleTilings.TerminalEscapes

end

/-! Lift the actual planar exterior through the full movie interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem LatticeUnitAdjacent.insertNth_same {d : ℕ} {u v : Site d}
    (h : LatticeUnitAdjacent u v) (i : Fin (d + 1)) (z : ℤ) :
    LatticeUnitAdjacent (Fin.insertNth (α := fun _ => ℤ) i z u) (Fin.insertNth (α := fun _ => ℤ) i z v) := by
  obtain ⟨j, hStep, hSame⟩ := h
  refine ⟨i.succAbove j, ?_, ?_⟩
  · simpa only [Fin.insertNth_apply_succAbove] using hStep
  · intro k hk
    obtain he | ⟨t, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
    · subst k
      simp only [Fin.insertNth_apply_same]
    · simpa only [Fin.insertNth_apply_succAbove] using (hSame t (fun he => hk (congrArg i.succAbove he)))

theorem regionPath_insertNth_line {d : ℕ} {U : Set (Site (d + 1))}
    (i : Fin (d + 1)) (p : Site d) (s t : ℤ) :
    let x (z : ℤ) := Fin.insertNth (α := fun _ => ℤ) i z p
    (∀ z, min s t ≤ z → z ≤ max s t → x z ∈ U) →
      RegionPath LatticeUnitAdjacent U (x s) (x t) := by
  intro x hSafe
  let C := TerminalEscapes.lineBox (x s) (x t)
  have hSub : C.cells ⊆ U := by
    intro u hu
    have hN := hu i
    change min (x s i) (x t i) ≤ u i ∧ u i < max (x s i) (x t i) + 1 at hN
    simp only [x, Fin.insertNth_apply_same] at hN
    have hU : u = x (u i) := by
      funext j
      obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
      · subst j
        simp only [x, Fin.insertNth_apply_same]
      · have hk := hu (i.succAbove k)
        change min (x s (i.succAbove k)) (x t (i.succAbove k)) ≤ u (i.succAbove k) ∧
          u (i.succAbove k) < max (x s (i.succAbove k)) (x t (i.succAbove k)) + 1 at hk
        simp only [x, Fin.insertNth_apply_succAbove, min_self, max_self] at hk ⊢
        omega
    rw [hU]
    exact hSafe _ hN.1 (by omega)
  have hP := C.unit_connected
    ((C.mem_finsetCells_iff _).mp (TerminalEscapes.line_source_mem (x s) (x t)))
    ((C.mem_finsetCells_iff _).mp (TerminalEscapes.line_target_mem (x s) (x t)))
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hSub h.1, hSub h.2.1, h.2.2⟩) hP

theorem RegionPathConnected.insertNth_prism {d : ℕ} {V : Set (Site d)}
    (hV : RegionPathConnected LatticeUnitAdjacent V) (i : Fin (d + 1)) (lo hi : ℤ) :
    RegionPathConnected LatticeUnitAdjacent {u : Site (d + 1) | lo ≤ u i ∧ u i < hi ∧ i.removeNth u ∈ V} := by
  let U : Set (Site (d + 1)) := {u | lo ≤ u i ∧ u i < hi ∧ i.removeNth u ∈ V}
  intro u v hu hv
  let x (z : ℤ) (p : Site d) := Fin.insertNth (α := fun _ => ℤ) i z p
  have hIns (z : ℤ) (hz : lo ≤ z ∧ z < hi) (p : Site d) (hp : p ∈ V) : x z p ∈ U := by
    change lo ≤ x z p i ∧ x z p i < hi ∧ i.removeNth (x z p) ∈ V
    simpa only [x, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hz.1 (And.intro hz.2 hp)
  have hPath := hV hu.2.2 hv.2.2
  have hCross : RegionPath LatticeUnitAdjacent U (x (u i) (i.removeNth u)) (x (u i) (i.removeNth v)) := by
    apply Relation.ReflTransGen.lift (x (u i)) ?_ hPath
    intro p q hpq
    exact ⟨hIns (u i) ⟨hu.1, hu.2.1⟩ p hpq.1, hIns (u i) ⟨hu.1, hu.2.1⟩ q hpq.2.1,
      hpq.2.2.insertNth_same i (u i)⟩
  have hLine : RegionPath LatticeUnitAdjacent U (x (u i) (i.removeNth v)) (x (v i) (i.removeNth v)) := by
    apply regionPath_insertNth_line i (i.removeNth v) (u i) (v i)
    intro z hz hz'
    exact hIns z ⟨by have hl := hu.1; have hr := hv.1; omega,
      by have hl := hu.2.1; have hr := hv.2.1; omega⟩ _ hv.2.2
  have hU : x (u i) (i.removeNth u) = u := Fin.insertNth_self_removeNth _ _
  have hV' : x (v i) (i.removeNth v) = v := Fin.insertNth_self_removeNth _ _
  simpa only [hU, hV'] using hCross.trans hLine

end ContinuousRectangleTilings

end

/-! In movie-first coordinates, a projected stationary box is the
movie prism over its two literal lateral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings











theorem phaseStationaryProjected_complement_connected {ι : Type} (I : Finset ι)
    (A : HalfOpenLatticeBox 2) (obstacle : ι → HalfOpenLatticeBox 2) (time : ℤ) (height : ℕ)
    (hPath : RegionPathConnected LatticeUnitAdjacent
      (A.cells \ ((I.biUnion fun p => (obstacle p).finsetCells) : Set (Site 2)))) :
    RegionPathConnected LatticeUnitAdjacent ((tailPrismBox time height A).cells \
      ((I.biUnion fun p => (tailPrismBox time height (obstacle p)).finsetCells) : Set (Site 3))) := by
  classical
  let planar := A.cells \ ((I.biUnion fun p => (obstacle p).finsetCells) : Set (Site 2))
  have hExact : (tailPrismBox time height A).cells \
      ((I.biUnion fun p => (tailPrismBox time height (obstacle p)).finsetCells) : Set (Site 3)) =
      {u : Site 3 | time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧ (0 : Fin 3).removeNth u ∈ planar} := by
    ext u
    change (u ∈ (tailPrismBox time height A).cells ∧
      u ∉ I.biUnion (fun p => (tailPrismBox time height (obstacle p)).finsetCells)) ↔ _
    rw [← (tailPrismBox time height A).mem_finsetCells_iff u, ← tailPrismCells_box, mem_tailPrismCells]
    change ((time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧ (fun j : Fin 2 => u j.succ) ∈ A.finsetCells) ∧
      u ∉ I.biUnion (fun p => (tailPrismBox time height (obstacle p)).finsetCells)) ↔
      time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧
        ((fun j : Fin 2 => u j.succ) ∈ A.cells ∧
          (fun j : Fin 2 => u j.succ) ∉ I.biUnion (fun p => (obstacle p).finsetCells))
    rw [← A.mem_finsetCells_iff]
    have hTail {p : ι} : u ∈ (tailPrismBox time height (obstacle p)).finsetCells ↔
        time ≤ u 0 ∧ u 0 < time + (height : ℤ) ∧ (fun j : Fin 2 => u j.succ) ∈ (obstacle p).finsetCells := by
      rw [← tailPrismCells_box, mem_tailPrismCells]
    simp only [Finset.mem_biUnion, hTail]
    constructor
    · rintro ⟨⟨hl, hu, hA⟩, hAvoid⟩
      refine ⟨hl, hu, hA, ?_⟩
      rintro ⟨p, hp, h⟩
      exact hAvoid ⟨p, hp, hl, hu, h⟩
    · rintro ⟨hl, hu, hA, hAvoid⟩
      refine ⟨⟨hl, hu, hA⟩, ?_⟩
      rintro ⟨p, hp, _, _, h⟩
      exact hAvoid ⟨p, hp, h⟩
  rw [hExact]
  exact hPath.insertNth_prism 0 time (time + (height : ℤ))

end ContinuousRectangleTilings

end

/-! The native normal-zero construction uses the literal lateral order
of the movie processor. Its planar paths lift to the exact slot products. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical







theorem tailLatticeBox_nativeFirst (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    tailLatticeBox (A.reindex (phaseNativeFirstEquiv axis f)) = phaseLateralBox A axis f := rfl

theorem phaseLateralBox_reindex_nativeFirst_symm (R : HalfOpenLatticeBox 3)
    (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    phaseLateralBox (R.reindex (phaseNativeFirstEquiv axis f).symm) axis f = tailLatticeBox R := by
  have inverse (j : Fin 2) : (phaseNativeFirstEquiv axis f).symm (axis.succAbove (f j)) = j.succ := by
    rw [← phaseNativeFirstEquiv_succ, Equiv.symm_apply_apply]
  apply HalfOpenLatticeBox.ext <;> funext j
  · change R.lower ((phaseNativeFirstEquiv axis f).symm (axis.succAbove (f j))) = R.lower j.succ
    rw [inverse]
  · change R.upper ((phaseNativeFirstEquiv axis f).symm (axis.succAbove (f j))) = R.upper j.succ
    rw [inverse]

theorem phaseNativeFirst_normal_lower_upper (R : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    (R.reindex (phaseNativeFirstEquiv axis f).symm).lower axis = R.lower 0 ∧
      (R.reindex (phaseNativeFirstEquiv axis f).symm).upper axis = R.upper 0 := by
  have he := (phaseNativeFirstEquiv axis f).symm_apply_apply 0
  rw [phaseNativeFirstEquiv_zero] at he
  exact ⟨congrArg R.lower he, congrArg R.upper he⟩

theorem nativeFirst_phaseSlice_to_moviePrisms_p2mProof_4785d6feff6a {ι : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2)
    (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (M : ℕ+)
    (z time : ℤ) (height : ℕ) (hHeight : 0 < height)
    (hPhase : ∀ r ∈ I, (W r).upper 0 ≡ z [ZMOD (M : ℤ)]) :
    let e := phaseNativeFirstEquiv axis f
    let native := fun r => (W r).reindex e.symm
    let active := I.filter fun r => (native r).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native r).upper axis
    let base := tailLatticeBox (A.reindex e)
    let planar := base.cells \ {p | liftSite z p ∈ I.biUnion (fun r => (W r).finsetCells)}
    RegionPathConnected LatticeUnitAdjacent planar → planar.Nonempty →
    let ambient := tailPrismBox time height (phaseLateralBox A axis f)
    let blocks := active.biUnion (fun r => (tailPrismBox time height (phaseLateralBox (native r) axis f)).finsetCells)
    RegionPathConnected LatticeUnitAdjacent (ambient.cells \ (blocks : Set (Site 3))) ∧
      (ambient.finsetCells \ blocks).Nonempty := by
  intro e native active base planar hConn hNE ambient blocks
  have hM : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
  have hExact : planar = (phaseLateralBox A axis f).cells \
      ((active.biUnion fun r => (phaseLateralBox (native r) axis f).finsetCells) : Set (Site 2)) := by
    have hFoot (r : ι) : phaseLateralBox (native r) axis f = tailLatticeBox (W r) :=
      phaseLateralBox_reindex_nativeFirst_symm (W r) axis f
    have hNormal (r : ι) (hr : r ∈ I) :
        ((native r).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native r).upper axis) ↔
        ((W r).lower 0 ≤ z ∧ z < (W r).upper 0) := by
      rw [(phaseNativeFirst_normal_lower_upper (W r) axis f).1,
        (phaseNativeFirst_normal_lower_upper (W r) axis f).2]
      constructor
      · exact fun h => ⟨h.1, by omega⟩
      · intro h
        have hd : (M : ℤ) ∣ (W r).upper 0 - z := Int.modEq_iff_dvd.mp (hPhase r hr).symm
        have hu := Int.le_of_dvd (sub_pos.mpr h.2) hd
        exact ⟨h.1, by omega⟩
    ext p
    change (p ∈ base.cells ∧ liftSite z p ∉ I.biUnion (fun r => (W r).finsetCells)) ↔
      p ∈ (phaseLateralBox A axis f).cells ∧
        p ∉ active.biUnion (fun r => (phaseLateralBox (native r) axis f).finsetCells)
    have hBase : base = phaseLateralBox A axis f := tailLatticeBox_nativeFirst A axis f
    rw [hBase]
    constructor
    · rintro ⟨hb, hn⟩
      refine ⟨hb, fun h => ?_⟩
      obtain ⟨r, hr, hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hrI, hrA⟩ := Finset.mem_filter.mp hr
      have hnR := (hNormal r hrI).mp hrA
      rw [hFoot r] at hp
      have ht : p ∈ (RodPrivateColumns.transverse (W r)).cells :=
        ((tailLatticeBox (W r)).mem_finsetCells_iff p).mp hp
      exact hn (Finset.mem_biUnion.mpr ⟨r, hrI, (mem_liftSite_box _ _ _).mpr ⟨hnR.1, hnR.2, ht⟩⟩)
    · rintro ⟨hb, hn⟩
      refine ⟨hb, fun h => ?_⟩
      obtain ⟨r, hr, hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hl, hu, ht⟩ := (mem_liftSite_box (W r) z p).mp hm
      apply hn
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, (hNormal r hr).mpr ⟨hl, hu⟩⟩, ?_⟩
      rw [hFoot r]
      exact ((tailLatticeBox (W r)).mem_finsetCells_iff p).mpr ht
  obtain ⟨p, hp⟩ := hNE
  rw [hExact] at hConn hp
  refine ⟨phaseStationaryProjected_complement_connected active _ _ time height hConn, ?_⟩
  have hTime : time < time + (height : ℤ) := lt_add_of_pos_right _ (Int.natCast_pos.mpr hHeight)
  refine ⟨liftSite time p, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · change liftSite time p ∈ (tailPrismBox time height (phaseLateralBox A axis f)).finsetCells
    rw [← tailPrismCells_box, mem_tailPrismCells]
    exact ⟨le_rfl, hTime, ((phaseLateralBox A axis f).mem_finsetCells_iff p).mpr hp.1⟩
  · intro h
    obtain ⟨r, hr, hm⟩ := Finset.mem_biUnion.mp h
    rw [← tailPrismCells_box, mem_tailPrismCells] at hm
    exact hp.2 (Finset.mem_biUnion.mpr ⟨r, hr, hm.2.2⟩)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.nativeFirst_phaseSlice_to_moviePrisms_p2mProof_4785d6feff6a := @ContinuousRectangleTilings.nativeFirst_phaseSlice_to_moviePrisms_p2mProof_4785d6feff6a
