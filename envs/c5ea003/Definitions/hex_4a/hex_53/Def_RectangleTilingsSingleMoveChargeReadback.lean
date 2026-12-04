-- Prove2me | Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
-- name    : RectangleTilingsSingleMoveChargeReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:53:11.530256+00:00
-- url     : https://prove2.me/theorems/4a53ed52-916e-5be2-b966-2ee6899d50fe
-- title:
--   RectangleTilingsSingleMoveChargeReadback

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_5f.hex_bd.Def_RectangleTilingsPhaseGroupedActiveSources
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting
import Definitions.hex_c1.hex_fd.Def_RectangleTilingsLocallyBoundedRoutedChart
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_b5.Def_RectangleTilingsRecodingFaceCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read a single physical move into the fixed-size charge catalogue.
A normal block either sees both original terminal cross-sections or
sees neither. The two visible charges cancel before any grid is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PeriodicMovieClip

theorem recodingSingleClip_slicePair {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (X : PeriodicMovieClip M movie) (shift : Site 3) (time : ℤ) (height before after : ℕ)
    (hHeight : (M : ℕ) ∣ height) (hDvd : ∀ j, (M : ℤ) ∣ shift j)
    (hKeep : shift X.normal = 0) (hPeriod : (M : ℕ) ∣ before + after)
    (hRoom : before + after ≤ height) :
    let L := X.atFace time before
    let R := (X.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    Disjoint L.movieCells R.movieCells ∧
    finiteRegionCharge P (L.movieCells ∪ R.movieCells) = 0 ∧
    L.phaseGroup = X.phaseGroup ∧ R.phaseGroup = X.phaseGroup ∧
    L.normalStart = X.normalStart ∧ R.normalStart = X.normalStart ∧
    L.normalLength = X.normalLength ∧ R.normalLength = X.normalLength ∧
    (0 < X.normalLength → Disjoint L.crossSection R.crossSection ∧
      finiteRegionCharge (deleteAxisPalette P X.axis) L.crossSection +
        finiteRegionCharge (deleteAxisPalette P X.axis) R.crossSection = 0) := by
  intro L R
  have hKeepShift : ∀ j, movie.succAbove j = X.axis → shift j = 0 := by
    intro j hj
    have he : j = X.normal := Fin.succAbove_right_injective hj
    simpa only [he] using hKeep
  have hNorm : ∀ j, movie.succAbove j = X.axis → (M : ℤ) ∣ X.footprint.upper j - X.footprint.lower j := by
    intro j hj
    have he : j = X.normal := Fin.succAbove_right_injective hj
    simpa only [he] using X.periodic
  have hSum := hP.recodingFacePair_charge_zero_four M hM movie X.axis (Fin.succAbove_ne _ _) X.footprint
    X.ordered hNorm shift hDvd hKeepShift time height before after hHeight hPeriod
  have hDis : Disjoint L.movieCells R.movieCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((mem_extrudedRegion _ _ _ _ u).mp hu).2.1
    have hr := ((mem_extrudedRegion _ _ _ _ u).mp hv).1
    change u movie < time + (before : ℤ) at hl
    change time + (height : ℤ) - (after : ℤ) ≤ u movie at hr
    have hw : ((before + after : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hRoom
    push_cast at hw
    omega
  have hZero : finiteRegionCharge P (L.movieCells ∪ R.movieCells) = 0 := by
    rw [finiteRegionCharge_union _ _ _ hDis]
    exact hSum
  have hs : R.normalStart = X.normalStart := X.translateFootprint_normalStart shift hKeep
  have hn : R.normalLength = X.normalLength := X.translateFootprint_normalLength shift
  refine ⟨hDis, hZero, rfl, PeriodicMovieClip.phaseGroup_congr_normal rfl hs, rfl, hs, rfl, hn, ?_⟩
  intro hLength
  have hlo : X.normalStart < X.normalStart + (X.normalLength : ℤ) := by
    have h := Int.ofNat_lt.mpr hLength
    omega
  have hRead (C : PeriodicMovieClip M movie) (ha : C.axis = X.axis)
      (hb : C.normalStart = X.normalStart) (hc : C.normalLength = X.normalLength) :
      projectedRegionSlice X.axis X.normalStart C.movieCells = C.crossSection := by
    change projectedRegionSlice X.axis X.normalStart
      (extrudedRegion movie C.start C.width C.footprint.finsetCells) = C.crossSection
    rw [← C.normalReadback, ha, hb, hc]
    ext u
    simp only [mem_projectedRegionSlice_extrudedRegion, le_refl, hlo, true_and]
  have h := congrArg (projectedSliceChargeMap P X.axis X.normalStart) hSum
  change projectedSliceChargeMap P X.axis X.normalStart
    (finiteRegionCharge P L.movieCells + finiteRegionCharge P R.movieCells) = _ at h
  rw [map_add, map_zero, projectedSliceChargeMap_finiteRegion, projectedSliceChargeMap_finiteRegion,
    hRead L rfl rfl rfl, hRead R rfl hs hn] at h
  refine ⟨?_, h⟩
  rw [← hRead L rfl rfl rfl, ← hRead R rfl hs hn]
  exact Finset.disjoint_left.mpr fun u hu hv =>
    Finset.disjoint_left.mp hDis ((mem_projectedRegionSlice _ _ _ _).mp hu)
      ((mem_projectedRegionSlice _ _ _ _).mp hv)

end PeriodicMovieClip



end ContinuousRectangleTilings


