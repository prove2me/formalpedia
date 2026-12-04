-- Prove2me | solution 1 for ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonParkedBlocks
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:39:45.705495+00:00
-- url     : https://prove2.me/submissions/95b32f80-ec6b-4854-87c2-aae0a41f627b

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Theorems.hex_75.hex_28.Thm_ContinuousRectangleTilings_actual_singletonParkedBlockGeometry
import Theorems.hex_f4.hex_48.Thm_ContinuousRectangleTilings_nativeFirst_phaseSlice_to_moviePrisms

/-! Interior phased endpoints are actual cuts of the clipped regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings



theorem regularIntervalCut_exists_of_phase (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + (C : ℤ) ≤ start + N) :
    ∃ k ≤ N / C, x = regularIntervalCut start N C k := by
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hd : (C : ℤ) ∣ x - start := Int.modEq_zero_iff_dvd.mp
    (by simpa only [sub_self] using hPhase.sub (Int.ModEq.refl start))
  obtain ⟨q, hq⟩ := hd
  have hqNonneg : 0 ≤ q := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hPos hn
    omega
  have hqCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqNonneg
  have hMul : (q.toNat + 1) * C ≤ N := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hqCast]
    nlinarith
  have hIndex : q.toNat < N / C := by
    have hh := (Nat.le_div_iff_mul_le hC).mpr hMul
    omega
  refine ⟨q.toNat, hIndex.le, ?_⟩
  rw [regularIntervalCut, if_pos hIndex]
  push_cast
  rw [hqCast, mul_comm]
  omega





end ContinuousRectangleTilings

end

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}







theorem HalfOpenLatticeBox.IsNestedIn.reindex {A B : HalfOpenLatticeBox n}
    (h : A.IsNestedIn B) (e : Fin m ≃ Fin n) :
    (A.reindex e).IsNestedIn (B.reindex e) := fun j => h (e j)

theorem HalfOpenLatticeBox.SeparatedBy.reindex {A B : HalfOpenLatticeBox n} {g : ℤ}
    (h : A.SeparatedBy B g) (e : Fin m ≃ Fin n) :
    (A.reindex e).SeparatedBy (B.reindex e) g := by
  obtain ⟨j, hJ⟩ := h
  refine ⟨e.symm j, ?_⟩
  simpa [HalfOpenLatticeBox.reindex] using hJ





end ContinuousRectangleTilings

end

/-! Projection of the actual stationary boxes through the active
transport direction preserves all lateral geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings



theorem HalfOpenLatticeBox.SeparatedBy.projected_of_common_normal
    {B C : HalfOpenLatticeBox 4} {i : Fin 4} {gap : ℤ} (h : B.SeparatedBy C gap)
    (hGap : 0 ≤ gap) (z : ℤ) (hB : B.lower i ≤ z ∧ z < B.upper i)
    (hC : C.lower i ≤ z ∧ z < C.upper i) :
    (projectedLatticeBox B i).SeparatedBy (projectedLatticeBox C i) gap := by
  obtain ⟨k, hk⟩ := h
  have hNe : k ≠ i := by
    intro hh
    subst k
    rcases hk with hk | hk <;> omega
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hk⟩

theorem HalfOpenLatticeBox.SeparatedBy.projected_stationary_phase
    {B C : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : B.SeparatedBy C gap) (hGap : 0 ≤ gap)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ)
    (z : ℤ) (hB : B.lower axis ≤ z ∧ z < B.upper axis)
    (hC : C.lower axis ≤ z ∧ z < C.upper axis) :
    (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).SeparatedBy
      (projectedLatticeBox (extrudedBox movie time height C) (movie.succAbove axis)) gap := by
  have hFull : (extrudedBox movie time height B).SeparatedBy (extrudedBox movie time height C) gap := by
    obtain ⟨j, hj⟩ := h
    exact ⟨movie.succAbove j, by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hj⟩
  exact hFull.projected_of_common_normal hGap z
    (by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hB)
    (by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hC)

theorem projected_stationary_phase_geometry (A B : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ) (wide wall : ℤ)
    (hNest : B.IsNestedIn A) (hH : wide ≤ (height : ℤ))
    (hWidth : ∀ j ≠ axis, wide ≤ B.upper j - B.lower j)
    (hWalls : ∀ j ≠ axis,
      (B.lower j = A.lower j ∨ wall ≤ B.lower j - A.lower j) ∧
      (B.upper j = A.upper j ∨ wall ≤ A.upper j - B.upper j))
    (hNotSpan : ∀ j ≠ axis, A.lower j < B.lower j ∨ B.upper j < A.upper j) :
    let i := movie.succAbove axis
    let full := projectedLatticeBox (extrudedBox movie time height A) i
    let plate := projectedLatticeBox (extrudedBox movie time height B) i
    plate.IsNestedIn full ∧
    (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
    (∀ j, (plate.lower j = full.lower j ∨ wall ≤ plate.lower j - full.lower j) ∧
      (plate.upper j = full.upper j ∨ wall ≤ full.upper j - plate.upper j)) ∧
    ProjectedRodExterior.NonspanningTwo full plate := by
  intro i full plate
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne movie axis).symm
  have hMovie (j : Fin 3) (hj : i.succAbove j = movie) :
      full.lower j = time ∧ full.upper j = time + (height : ℤ) ∧
      plate.lower j = time ∧ plate.upper j = time + (height : ℤ) := by
    simp [full, plate, projectedLatticeBox, Fin.removeNth, hj, extrudedBox_normal_lower, extrudedBox_normal_upper]
  have hBase (j k : Fin 3) (hk : i.succAbove j = movie.succAbove k) :
      full.lower j = A.lower k ∧ full.upper j = A.upper k ∧
      plate.lower j = B.lower k ∧ plate.upper j = B.upper k := by
    simp [full, plate, projectedLatticeBox, Fin.removeNth, hk, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
  have hBaseNe (j k : Fin 3) (hk : i.succAbove j = movie.succAbove k) : k ≠ axis :=
    fun he => (Fin.succAbove_ne i j) (hk.trans (congrArg movie.succAbove he))
  have hData (j : Fin 3) :
      full.lower j ≤ plate.lower j ∧ plate.lower j ≤ plate.upper j ∧ plate.upper j ≤ full.upper j ∧
      wide ≤ plate.upper j - plate.lower j ∧
      (plate.lower j = full.lower j ∨ wall ≤ plate.lower j - full.lower j) ∧
      (plate.upper j = full.upper j ∨ wall ≤ full.upper j - plate.upper j) ∧
      (j ≠ m → full.lower j < plate.lower j ∨ plate.upper j < full.upper j) := by
    obtain he | ⟨k, hk⟩ := Fin.eq_self_or_eq_succAbove movie (i.succAbove j)
    · obtain ⟨hL, hU, hPL, hPU⟩ := hMovie j he
      rw [hL, hU, hPL, hPU, add_sub_cancel_left]
      refine ⟨le_rfl, by omega, le_rfl, hH, Or.inl rfl, Or.inl rfl, ?_⟩
      intro h
      exact (h (Fin.succAbove_right_injective (he.trans hm.symm))).elim
    · obtain ⟨hL, hU, hPL, hPU⟩ := hBase j k hk
      have hka := hBaseNe j k hk
      rw [hL, hU, hPL, hPU]
      exact ⟨(hNest k).1, (hNest k).2.1, (hNest k).2.2, hWidth k hka,
        (hWalls k hka).1, (hWalls k hka).2, fun _ => hNotSpan k hka⟩
  refine ⟨fun j => ⟨(hData j).1, (hData j).2.1, (hData j).2.2.1⟩,
    fun j => (hData j).2.2.2.1,
    fun j => ⟨(hData j).2.2.2.2.1, (hData j).2.2.2.2.2.1⟩, ?_⟩
  let u := m.succAbove (0 : Fin 2)
  let v := m.succAbove (1 : Fin 2)
  have hUV : u ≠ v := fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
  exact ⟨u, v, hUV, (hData u).2.2.2.2.2.2 (Fin.succAbove_ne _ _),
    (hData v).2.2.2.2.2.2 (Fin.succAbove_ne _ _)⟩


theorem HasRegularEndpoints.projected_stationary_phase {A B : HalfOpenLatticeBox 3} {C : ℕ}
    (hC : 0 < C) (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ) (hHeight : C ≤ height)
    (hGrid : ∀ k ≠ axis,
      ∃ lo ≤ regularBoxWidth A k / C, ∃ hi ≤ regularBoxWidth A k / C,
        B.lower k = regularIntervalCut (A.lower k) (regularBoxWidth A k) C lo ∧
        B.upper k = regularIntervalCut (A.lower k) (regularBoxWidth A k) C hi) :
    HasRegularEndpoints
      (projectedLatticeBox (extrudedBox movie time height A) (movie.succAbove axis)) C
      (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)) := by
  let i := movie.succAbove axis
  let A' := projectedLatticeBox (extrudedBox movie time height A) i
  let B' := projectedLatticeBox (extrudedBox movie time height B) i
  intro j
  change ∃ lo ≤ regularBoxWidth A' j / C, ∃ hi ≤ regularBoxWidth A' j / C,
    B'.lower j = regularIntervalCut (A'.lower j) (regularBoxWidth A' j) C lo ∧
      B'.upper j = regularIntervalCut (A'.lower j) (regularBoxWidth A' j) C hi
  obtain he | ⟨k,hk⟩ := Fin.eq_self_or_eq_succAbove movie (i.succAbove j)
  · have hAlt (X : HalfOpenLatticeBox 3) :
        (projectedLatticeBox (extrudedBox movie time height X) i).lower j = time ∧
        (projectedLatticeBox (extrudedBox movie time height X) i).upper j = time + (height : ℤ) := by
      simp [projectedLatticeBox, Fin.removeNth, he, extrudedBox_normal_lower, extrudedBox_normal_upper]
    have ha₁ : A'.lower j = time := (hAlt A).1
    have ha₂ : A'.upper j = time + (height : ℤ) := (hAlt A).2
    have hb₁ : B'.lower j = time := (hAlt B).1
    have hb₂ : B'.upper j = time + (height : ℤ) := (hAlt B).2
    have hw : regularBoxWidth A' j = height := by
      simp only [regularBoxWidth, ha₁, ha₂, add_sub_cancel_left, Int.toNat_natCast]
    rw [hw, ha₁, hb₁, hb₂]
    exact ⟨0, Nat.zero_le _, height / C, le_rfl, (regularIntervalCut_start _ _ _ hC hHeight).symm,
      (regularIntervalCut_end _ _ _).symm⟩
  · have hNe : k ≠ axis :=
      fun h => (Fin.succAbove_ne i j) (hk.trans (congrArg movie.succAbove h))
    have hAlt (X : HalfOpenLatticeBox 3) :
        (projectedLatticeBox (extrudedBox movie time height X) i).lower j = X.lower k ∧
        (projectedLatticeBox (extrudedBox movie time height X) i).upper j = X.upper k := by
      simp [projectedLatticeBox, Fin.removeNth, hk, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    have ha₁ : A'.lower j = A.lower k := (hAlt A).1
    have ha₂ : A'.upper j = A.upper k := (hAlt A).2
    have hb₁ : B'.lower j = B.lower k := (hAlt B).1
    have hb₂ : B'.upper j = B.upper k := (hAlt B).2
    have hw : regularBoxWidth A' j = regularBoxWidth A k := by
      simp only [regularBoxWidth, ha₁, ha₂]
    rw [hw, ha₁, hb₁, hb₂]
    exact hGrid k hNe

end ContinuousRectangleTilings

end

/-! In movie-first coordinates, a projected stationary box is the
movie prism over its two literal lateral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings





theorem phaseLateralEquiv_spec (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie) (j : Fin 2) :
    movie.succAbove (axis.succAbove (phaseLateralEquiv movie axis e hMovie j)) =
      (movie.succAbove axis).succAbove (e j.succ) :=
  (exists_phaseLateralCoordinate movie axis e hMovie j).choose_spec



theorem projected_stationary_phase_movieFirst (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e =
      tailPrismBox time height (phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie)) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e 0)) = time
      rw [hMovie, extrudedBox_normal_lower]
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e k.succ)) =
        B.lower (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_lower]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e 0)) = time + (height : ℤ)
      rw [hMovie, extrudedBox_normal_upper]
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e k.succ)) =
        B.upper (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_upper]



end ContinuousRectangleTilings

end

/-! Transfer the exact stationary block guards to the global
movie-first chart used by the grouped target solver. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem HasRegularEndpoints.reindex_phase {m n : ℕ} {A B : HalfOpenLatticeBox n} {C : ℕ}
    (h : HasRegularEndpoints A C B) (e : Fin m ≃ Fin n) :
    HasRegularEndpoints (A.reindex e) C (B.reindex e) := fun j => h (e j)

theorem ProjectedRodExterior.NonspanningTwo.reindex_phase {A B : HalfOpenLatticeBox 3}
    (h : NonspanningTwo A B) (e : Fin 3 ≃ Fin 3) : NonspanningTwo (A.reindex e) (B.reindex e) := by
  obtain ⟨j, k, hjk, hj, hk⟩ := h
  refine ⟨e.symm j, e.symm k, e.symm.injective.ne hjk, ?_, ?_⟩
  · simpa only [HalfOpenLatticeBox.reindex, reindexSite_apply, e.apply_symm_apply] using hj
  · simpa only [HalfOpenLatticeBox.reindex, reindexSite_apply, e.apply_symm_apply] using hk





theorem projected_stationary_phase_foreign_geometry_movieFirst (A B : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ) (wide wall : ℤ)
    (hAtlas : let target := movie.succAbove axis
      let base := projectedLatticeBox (extrudedBox movie time height A) target
      let plate := projectedLatticeBox (extrudedBox movie time height B) target
      plate.IsNestedIn base ∧
        (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
        (∀ j, (plate.lower j = base.lower j ∨ wall ≤ plate.lower j - base.lower j) ∧
          (plate.upper j = base.upper j ∨ wall ≤ base.upper j - plate.upper j)) ∧ NonspanningTwo base plate) :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) target).reindex e
    let plate := (projectedLatticeBox (extrudedBox movie time height B) target).reindex e
    plate.IsNestedIn base ∧
      (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
      (∀ j, (plate.lower j = base.lower j ∨ wall ≤ plate.lower j - base.lower j) ∧
        (plate.upper j = base.upper j ∨ wall ≤ base.upper j - plate.upper j)) ∧ NonspanningTwo base plate := by
  intro target e base plate
  obtain ⟨hN, hW, hWall, hSpan⟩ := hAtlas
  exact ⟨hN.reindex e, fun j => hW (e j), fun j => hWall (e j), hSpan.reindex_phase e⟩

end ContinuousRectangleTilings

end

/-! Original protected source guards survive on an actual common active
normal slice. A guard cannot be witnessed solely in the deleted axis
when both literal source intervals contain the same slice coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







theorem HalfOpenLatticeBox.SeparatedBy.projected_of_common_coordinate
    {n : ℕ} {A B : HalfOpenLatticeBox (n + 1)} {normal : Fin (n + 1)} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap) (z : ℤ)
    (hA : A.lower normal ≤ z ∧ z < A.upper normal)
    (hB : B.lower normal ≤ z ∧ z < B.upper normal) :
    (dropLatticeBoxCoordinate A normal).SeparatedBy (dropLatticeBoxCoordinate B normal) gap := by
  obtain ⟨k, hk⟩ := h
  have hNe : k ≠ normal := by
    intro hkn
    subst k
    rcases hk with hk | hk <;> omega
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hk⟩











end ContinuousRectangleTilings

end

/-! Exact late frame guards on a common actual normal slice. Projection
and coordinate ordering preserve the supplied physical guard; they do
not enlarge an early source separation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.phaseLateral_of_common_axis
    {A B : HalfOpenLatticeBox 3} {axis : Fin 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap) (z : ℤ)
    (hA : A.lower axis ≤ z ∧ z < A.upper axis)
    (hB : B.lower axis ≤ z ∧ z < B.upper axis) (f : Fin 2 ≃ Fin 2) :
    (phaseLateralBox A axis f).SeparatedBy (phaseLateralBox B axis f) gap := by
  exact (h.projected_of_common_coordinate hGap z hA hB).reindex f

theorem phaseLateralBox_eq_stationary_tail (movie : Fin 4) (axis : Fin 3)
    (e : Fin 3 ≃ Fin 3) (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    tailLatticeBox ((projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e) =
      phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie) := by
  rw [projected_stationary_phase_movieFirst movie axis e hMovie time height B]
  rfl



end ContinuousRectangleTilings

/-! A wall-trimmed grid based at the literal lower wall refines the
clipped regular grid of every positive dividing mesh.  The upper wall
keeps its arbitrary residue.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem RegularCutAt.of_wallTrimmedGridCuts {d C fine : ℕ}
    (B : HalfOpenLatticeBox d) (j : Fin d) (x : ℤ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hSpan : (C : ℤ) ≤ B.upper j - B.lower j)
    (hx : x ∈ wallTrimmedGridCuts (B.lower j) (B.upper j) (B.lower j) fine) :
    RegularCutAt B C j x := by
  let N := regularBoxWidth B j
  have hN : (N : ℤ) = B.upper j - B.lower j :=
    Int.toNat_of_nonneg (by have hn := Int.natCast_nonneg C; omega)
  have hCN : C ≤ N := by
    apply Int.ofNat_le.mp
    rw [hN]
    exact hSpan
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨0, Nat.zero_le _, (regularIntervalCut_start _ _ _ hC hCN).symm⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · refine ⟨N / C, le_rfl, ?_⟩
    rw [regularIntervalCut_end, hN]
    ring
  obtain ⟨hBounds, hPhase⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hBounds
  have hCF : (C : ℤ) ≤ fine := Int.ofNat_le.mpr (Nat.le_of_dvd hFine hDiv)
  apply regularIntervalCut_exists_of_phase (B.lower j) x N C hC
    (hPhase.of_dvd (Int.natCast_dvd_natCast.mpr hDiv))
  · have hn := Int.natCast_nonneg fine
    omega
  · rw [hN]
    omega



end ContinuousRectangleTilings

end

/-! Embed the same positive normal-first spine into every actual target
block.  Its original slice paths, literal fine cuts and positive wrapper
are transported without changing any physical box or projected owner.
-/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_projected_nativeGeometry
    {Q : Finset (Box 3)} (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3)
    (lo hi time : ℤ) (M : ℕ+) (height C fine : ℕ)
    (hHeight : 0 < height) (hC : 0 < C) (hFit : C ≤ height)
    (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hSpan : ∀ j ≠ axis, (C : ℤ) ≤ A.upper j - A.lower j) :
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3) (physical outside : Finset (Site 3)),
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower physical outside F →
    ∀ z, lo ≤ z → z < hi → z ≡ lo [ZMOD (M : ℤ)] →
    let native := fun p => (F p).reindex e.symm
    let active := Finset.univ.filter fun p => (native p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native p).upper axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) (movie.succAbove axis)).reindex eMovie
    let box := fun p => (projectedLatticeBox (extrudedBox movie time height (native p)) (movie.succAbove axis)).reindex eMovie
    (∀ p ∈ active, HasRegularEndpoints base C (box p)) ∧
      RegionPathConnected LatticeUnitAdjacent (base.cells \ ((active.biUnion fun p => (box p).finsetCells) : Set (Site 3))) ∧
      (base.finsetCells \ active.biUnion (fun p => (box p).finsetCells)).Nonempty := by
  intro eMovie f e normalized ν inst F physical outside S z hLo hHi hZ native active base box
  have hGrid (p : ν) (j : Fin 3) (hj : j ≠ axis) :
      ∃ l ≤ regularBoxWidth A j / C, ∃ r ≤ regularBoxWidth A j / C,
        (native p).lower j = regularIntervalCut (A.lower j) (regularBoxWidth A j) C l ∧
        (native p).upper j = regularIntervalCut (A.lower j) (regularBoxWidth A j) C r := by
    let k := e.symm j
    have hk : k ≠ 0 := by
      intro hk
      apply hj
      have he := congrArg e hk
      simpa only [k, e.apply_symm_apply, e, phaseNativeFirstEquiv_zero] using he
    have hSp : (C : ℤ) ≤ normalized.upper k - normalized.lower k := by
      simpa only [normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hSpan j hj
    obtain ⟨l, hl, hL⟩ := RegularCutAt.of_wallTrimmedGridCuts normalized k ((F p).lower k) hC hFine hDiv hSp
      (S.fineCuts p k hk).1
    obtain ⟨r, hr, hR⟩ := RegularCutAt.of_wallTrimmedGridCuts normalized k ((F p).upper k) hC hFine hDiv hSp
      (S.fineCuts p k hk).2
    refine ⟨l, ?_, r, ?_, ?_, ?_⟩
    · simpa only [regularBoxWidth, normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hl
    · simpa only [regularBoxWidth, normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hr
    · simpa only [regularBoxWidth, normalized, native, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hL
    · simpa only [regularBoxWidth, normalized, native, HalfOpenLatticeBox.reindex, reindexSite_apply, k, e.apply_symm_apply] using hR
  have hPaths := nativeFirst_phaseSlice_to_moviePrisms A axis f Finset.univ F M z time height hHeight
    (fun p _ => (S.normal p).2.2.trans hZ.symm) (S.slice z hLo hHi).1 (S.slice z hLo hHi).2
  refine ⟨fun p _ => (HasRegularEndpoints.projected_stationary_phase hC movie axis time height hFit
    (hGrid p)).reindex_phase eMovie, ?_, ?_⟩
  all_goals
    have hBase : base = tailPrismBox time height (phaseLateralBox A axis f) :=
      projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height A
    have hBoxes : box = fun p => tailPrismBox time height (phaseLateralBox (native p) axis f) := by
      funext p
      exact projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height (native p)
    rw [hBase, hBoxes]
  · exact hPaths.1
  · exact hPaths.2



end ContinuousRectangleTilings

end

/-! Read the actual face, widths and protected tangent margins of a
parked collector terminal after projecting out its own normal. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem parkedPhaseBox_geometry (X : PeriodicMovieClip M movie)
    (A : HalfOpenLatticeBox 3) (time : ℤ) (height minWidth maxWidth margin : ℕ) (upper : Bool)
    (hNest : X.footprint.IsNestedIn A)
    (hTime : time ≤ X.start ∧ X.start + (X.width : ℤ) ≤ time + (height : ℤ))
    (hFace : if upper then X.start + (X.width : ℤ) = time + (height : ℤ) else X.start = time)
    (hMovie : minWidth ≤ X.width ∧ X.width ≤ maxWidth)
    (hWidth : ∀ j ≠ X.normal, (minWidth : ℤ) ≤ X.footprint.upper j - X.footprint.lower j ∧
      X.footprint.upper j - X.footprint.lower j ≤ (maxWidth : ℤ))
    (hMargin : ∀ j ≠ X.normal, A.lower j + (margin : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (margin : ℤ) ≤ A.upper j) :
    let e := phaseMovieFirstEquiv movie X.normal
    let base := (projectedLatticeBox (extrudedBox movie time height A) X.axis).reindex e
    let old := (projectedLatticeBox X.box X.axis).reindex e
    old.IsNestedIn base ∧ (if upper then old.upper 0 = base.upper 0 else old.lower 0 = base.lower 0) ∧
    (∀ j, (minWidth : ℤ) ≤ old.upper j - old.lower j ∧ old.upper j - old.lower j ≤ (maxWidth : ℤ)) ∧
    (∀ j : Fin 2, base.lower j.succ + (margin : ℤ) ≤ old.lower j.succ ∧
      old.upper j.succ + (margin : ℤ) ≤ base.upper j.succ) := by
  intro e base old
  let f := phaseLateralEquiv movie X.normal e (phaseMovieFirstEquiv_spec movie X.normal)
  have hB : base = tailPrismBox time height (phaseLateralBox A X.normal f) :=
    projected_stationary_phase_movieFirst movie X.normal e (phaseMovieFirstEquiv_spec movie X.normal) time height A
  have hO : old = tailPrismBox X.start X.width (phaseLateralBox X.footprint X.normal f) :=
    projected_stationary_phase_movieFirst movie X.normal e (phaseMovieFirstEquiv_spec movie X.normal) X.start X.width X.footprint
  rw [hB, hO]
  constructor
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change time ≤ X.start ∧ X.start ≤ X.start + (X.width : ℤ) ∧
        X.start + (X.width : ℤ) ≤ time + (height : ℤ)
      exact ⟨hTime.1, by omega, hTime.2⟩
    · exact hNest (X.normal.succAbove (f k))
  refine ⟨hFace, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · have hLow := Int.ofNat_le.mpr hMovie.1
      have hHigh := Int.ofNat_le.mpr hMovie.2
      change (minWidth : ℤ) ≤ X.start + (X.width : ℤ) - X.start ∧
        X.start + (X.width : ℤ) - X.start ≤ (maxWidth : ℤ)
      omega
    · exact hWidth (X.normal.succAbove (f k)) (Fin.succAbove_ne _ _)
  · intro j
    exact hMargin (X.normal.succAbove (f j)) (Fin.succAbove_ne _ _)

end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! Actual singleton collector blocks from a positive normal-first
spine, unchanged parked clips and the actual selected continuing boxes.
All solver-side regularity, paths and projected guards are derived from
literal original-coordinate geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_singletonParkedBlocks_p2mProof_3e2656176ed6
    {Q : Finset (Box 3)} (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3)
    (lo time : ℤ) (M : ℕ+) (n height minimum oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ axis, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    let hi := lo + ((n * (M : ℕ) : ℕ) : ℤ)
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν ε τ : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3) (physical outside : Finset (Site 3))
      (J : Finset ε) (E : ε → HalfOpenLatticeBox 3) (S : Finset τ)
      (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    let native := fun p => (F p).reindex e.symm
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower physical outside F →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ axis, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ axis, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
    ((J : Set ε).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ J, ∀ q, (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1)) →
    (∀ p ∈ S, (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q, (clip p).footprint.SeparatedBy (native q)
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    let target := movie.succAbove axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) target).reindex eMovie
    let projected := fun B => (projectedLatticeBox (extrudedBox movie time height B) target).reindex eMovie
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex eMovie
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ lo [ZMOD (M : ℤ)]
    ∀ k < n,
    let z := lo + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW := Finset.univ.filter fun p => (native p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native p).upper axis
    let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
    let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
    ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
      base activeW activeE activeS (fun p => projected (native p)) (fun p => projected (E p))
      (fun p => activeS.filter fun q => q = p) packet (fun p => parkedTerminalFrame oldClear (packet p)) upper := by
  intro hi eMovie f e normalized ν ε τ inst F physical outside J E S clip upper native
    spine hE hEPair hENative hClip hClipPair hClipE hClipNative target base projected packet group k hk z activeW activeE activeS
  have hHeight : 0 < height := by exact_mod_cast (show (0 : ℤ) < height by omega)
  have hFit : C ≤ height := by have hc := Int.ofNat_le.mpr (Nat.zero_le C); exact_mod_cast (show (C : ℤ) ≤ height by omega)
  have hZ : z ≡ lo [ZMOD (M : ℤ)] := by
    exact (Int.ModEq.refl lo).add (Int.modEq_zero_iff_dvd.mpr
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left (M : ℕ) k))) |>.trans (by simp)
  have hZLo : lo ≤ z := by dsimp only [z]; omega
  have hZHi : z < hi := by
    have hp : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    have hn := Int.ofNat_le.mpr (Nat.mul_le_mul_right (M : ℕ) (Nat.succ_le_of_lt hk))
    dsimp only [hi, z]
    push_cast at hn ⊢
    nlinarith
  obtain ⟨hReg, hConn, hNE⟩ := PositivePhaseSpine.nativeFirst_projected_nativeGeometry
    movie axis A lo hi time M height C fine hHeight hC hFit hFine hDiv
    (fun j hj => by have h := hLateral j hj; push_cast at h; omega) F physical outside spine z hZLo hZHi hZ
  have hNativeActive (p : ν) (hp : p ∈ activeW) : (native p).lower axis ≤ z ∧ z < (native p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    omega
  have hForeignActive (p : ε) (hp : p ∈ activeE) : (E p).lower axis ≤ z ∧ z < (E p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    omega
  have hSource (p : τ) (hp : p ∈ activeS) : p ∈ S ∧ (clip p).normal = axis ∧
      (clip p).footprint.lower axis ≤ z ∧ z < (clip p).footprint.upper axis := by
    obtain ⟨hpG, hActive⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hAxis, hPhase⟩ := Finset.mem_filter.mp hpG
    have hn : (clip p).normal = axis := Fin.succAbove_right_injective hAxis
    rw [(clip p).normalLength_cast, add_sub_cancel, PeriodicMovieClip.normalStart, hn] at hActive
    exact ⟨hpS, hn, hActive⟩
  have hTail (p : τ) (hp : p ∈ activeS) : tailLatticeBox (packet p) = phaseLateralBox (clip p).footprint axis f := by
    change tailLatticeBox ((projectedLatticeBox (clip p).box (clip p).axis).reindex eMovie) = _
    rw [PeriodicMovieClip.axis, (hSource p hp).2.1, PeriodicMovieClip.box]
    exact phaseLateralBox_eq_stationary_tail movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
      (clip p).start (clip p).width (clip p).footprint
  apply actual_singletonParkedBlockGeometry minimum oldBound oldClear C mesh base activeW activeE activeS
    (fun p => projected (native p)) (fun p => projected (E p)) packet upper
  · intro j
    have hBase : base = tailPrismBox time height (phaseLateralBox A axis f) :=
      projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height A
    change ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ base.upper j.succ - base.lower j.succ
    rw [hBase]
    exact hLateral (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
  · have hBase : base = tailPrismBox time height (phaseLateralBox A axis f) :=
      projected_stationary_phase_movieFirst movie axis eMovie (phaseMovieFirstEquiv_spec movie axis) time height A
    change _ ≤ base.upper 0 - base.lower 0
    rw [hBase]
    simpa only [tailPrismBox, Fin.cons_zero, add_sub_cancel_left] using hTime
  · exact hReg
  · exact hConn
  · exact hNE
  · intro p hp
    obtain ⟨hn, hw, hm, hs⟩ := hE p (Finset.mem_filter.mp hp).1
    have hg := projected_stationary_phase_geometry A (E p) movie axis time height (C : ℤ) (4 * (C : ℤ)) hn
      (Int.ofNat_le.mpr hFit) hw hm hs
    obtain ⟨hN, hWidth, hWall, hSpan⟩ := projected_stationary_phase_foreign_geometry_movieFirst A (E p)
      movie axis time height (C : ℤ) (4 * (C : ℤ)) hg
    exact ⟨hN, hSpan, hWidth, hWall⟩
  · intro p hp q hq hne
    exact ((hEPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne).projected_stationary_phase
      (by positivity) movie axis time height z (hForeignActive p hp) (hForeignActive q hq)).reindex eMovie
  · intro p hp q hq
    exact ((hENative p (Finset.mem_filter.mp hp).1 q).projected_stationary_phase
      (by positivity) movie axis time height z (hForeignActive p hp) (hNativeActive q hq)).reindex eMovie
  · intro p hp
    have h := hClip p (hSource p hp).1
    have hg := (clip p).parkedPhaseBox_geometry A time height minimum oldBound oldClear (upper p)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    simpa only [packet, base, target, eMovie, PeriodicMovieClip.axis, (hSource p hp).2.1] using hg
  · intro p hp q hq hne hSide
    rw [hTail p hp, hTail q hq]
    exact (hClipPair (hSource p hp).1 (hSource q hq).1 hne hSide).phaseLateral_of_common_axis
      (by positivity) z (hSource p hp).2.2 (hSource q hq).2.2 f
  · intro p hp q hq
    rw [hTail p hp, phaseLateralBox_eq_stationary_tail movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)]
    exact (hClipE p (hSource p hp).1 q (Finset.mem_filter.mp hq).1).phaseLateral_of_common_axis
      (by positivity) z (hSource p hp).2.2 (hForeignActive q hq) f
  · intro p hp q hq
    rw [hTail p hp, phaseLateralBox_eq_stationary_tail movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)]
    exact (hClipNative p (hSource p hp).1 q).phaseLateral_of_common_axis
      (by positivity) z (hSource p hp).2.2 (hNativeActive q hq) f

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonParkedBlocks_p2mProof_3e2656176ed6 := @ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonParkedBlocks_p2mProof_3e2656176ed6
