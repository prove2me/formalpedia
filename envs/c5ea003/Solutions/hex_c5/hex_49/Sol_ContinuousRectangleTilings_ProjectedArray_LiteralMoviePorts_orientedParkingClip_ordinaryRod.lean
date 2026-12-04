-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.orientedParkingClip_ordinaryRod
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:18:56.509587+00:00
-- url     : https://prove2.me/submissions/21c99933-1175-478d-a679-ec7b803b910e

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors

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

/-! A gap between two exact source ports at the same movie face is a
genuine projected gap. A positive periodic support is at least one period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)}



theorem one_period_le_normalLength
    (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength := by
  let C := S.asPeriodicMovieClip p
  have hPos : 0 < (C.normalLength : ℤ) := by
    rw [C.normalLength_cast]
    change (0 : ℤ) < (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq]
    exact sub_pos.mpr (S.normal_pos p)
  exact Nat.le_of_dvd (Int.natCast_pos.mp hPos) C.normalLength_dvd

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! The parking hypotheses follow from the unchanged exposed machine
ports and the actual margins of their shared room. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)



theorem orientedParkingClip_normal_lower (p : Fin T.count) :
    (M : ℤ) ≤ (T.orientedParkingClip p).footprint.upper (T.orientedParkingClip p).normal -
      (T.orientedParkingClip p).footprint.lower (T.orientedParkingClip p).normal := by
  have h := Int.ofNat_le.mpr (T.one_period_le_normalLength p)
  change (M : ℤ) ≤ ((T.asPeriodicMovieClip p).normalLength : ℤ) at h
  rw [PeriodicMovieClip.normalLength_cast] at h
  exact h





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Reveal the actual local event ports in their preselected parking bank. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PreselectedTransverseLanes

variable {ι κ η : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}



variable (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)



end PreselectedTransverseLanes

namespace ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_positive (p : Fin T.count) (j : Fin 3) :
    (T.orientedParkingClip p).footprint.lower j < (T.orientedParkingClip p).footprint.upper j := by
  by_cases hj : j = (T.orientedParkingClip p).normal
  · subst j
    exact sub_pos.mp ((Int.natCast_pos.mpr M.pos).trans_le (T.orientedParkingClip_normal_lower p))
  · exact sub_pos.mp (T.orientedParkingClip_transverse p j hj).1

/-- A protected event stream has the exact normal wall alternatives and
positive transverse margins required by the stationary-aware unary solver. -/
theorem orientedParkingClip_ordinaryRod_p2mProof_499bb136e085
    (B : HalfOpenLatticeBox 3) (minimum shortWidth rawBound clearance reserve : ℕ) (guard : ℤ)
    (hMinM : minimum ≤ (M : ℕ)) (hMinWidth : minimum ≤ shortWidth) (hBound : upper ≤ rawBound)
    (hClearance : clearance ≤ reserve) (hGuard : (clearance : ℤ) ≤ guard) (hReserve : 0 < reserve)
    (hWidth : ∀ p j, j ≠ T.normal p → (shortWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hProtect : ∀ p, EventStreamProtection B movie (T.box p) (T.normal p) reserve guard)
    (p : Fin T.count) :
    StationaryUnaryRod B (T.orientedParkingClip p) minimum rawBound clearance := by
  let X := T.orientedParkingClip p
  have hAxis : movie.succAbove X.normal = T.normal p := T.clipNormal_eq p
  have hTrans (j : Fin 3) (hj : j ≠ X.normal) :
      B.lower j + (clearance : ℤ) ≤ X.footprint.lower j ∧
      X.footprint.upper j + (clearance : ℤ) ≤ B.upper j := by
    have hAxisNe : movie.succAbove j ≠ T.normal p := fun h => hj (Fin.succAbove_right_injective (h.trans hAxis.symm))
    obtain ⟨hl, hu⟩ := (hProtect p).transverseInset j hAxisNe
    change guard ≤ X.footprint.lower j - B.lower j at hl
    change guard ≤ B.upper j - X.footprint.upper j at hu
    exact ⟨by omega, by omega⟩
  have hWall :
      (X.footprint.lower X.normal = B.lower X.normal ∨ (reserve : ℤ) ≤ X.footprint.lower X.normal - B.lower X.normal) ∧
      (X.footprint.upper X.normal = B.upper X.normal ∨ (reserve : ℤ) ≤ B.upper X.normal - X.footprint.upper X.normal) := by
    change ((T.box p).lower (movie.succAbove X.normal) = B.lower X.normal ∨
      (reserve : ℤ) ≤ (T.box p).lower (movie.succAbove X.normal) - B.lower X.normal) ∧
      ((T.box p).upper (movie.succAbove X.normal) = B.upper X.normal ∨
        (reserve : ℤ) ≤ B.upper X.normal - (T.box p).upper (movie.succAbove X.normal))
    rw [hAxis]
    exact (hProtect p).normalWalls X.normal hAxis
  have hFar : (reserve : ℤ) ≤ X.footprint.lower X.normal - B.lower X.normal ∨
      (reserve : ℤ) ≤ B.upper X.normal - X.footprint.upper X.normal := by
    change (reserve : ℤ) ≤ (T.box p).lower (movie.succAbove X.normal) - B.lower X.normal ∨
      (reserve : ℤ) ≤ B.upper X.normal - (T.box p).upper (movie.succAbove X.normal)
    rw [hAxis]
    exact (hProtect p).oneFarEnd X.normal hAxis
  have hCast : (clearance : ℤ) ≤ reserve := Int.ofNat_le.mpr hClearance
  have hNormal : (X.footprint.lower X.normal = B.lower X.normal ∨
      (clearance : ℤ) ≤ X.footprint.lower X.normal - B.lower X.normal) ∧
      (X.footprint.upper X.normal = B.upper X.normal ∨
      (clearance : ℤ) ≤ B.upper X.normal - X.footprint.upper X.normal) :=
    ⟨hWall.1.imp_right (hCast.trans ·), hWall.2.imp_right (hCast.trans ·)⟩
  have hNest : X.footprint.IsNestedIn B := by
    intro j
    have ho := (T.orientedParkingClip_positive p j).le
    by_cases hj : j = X.normal
    · subst j
      obtain ⟨hl, hu⟩ := hWall
      have hn := Int.natCast_nonneg reserve
      exact ⟨by rcases hl with h | h <;> omega, ho, by rcases hu with h | h <;> omega⟩
    · obtain ⟨hl, hu⟩ := hTrans j hj
      have hn := Int.natCast_nonneg clearance
      exact ⟨by omega, ho, by omega⟩
  refine ⟨hNest, ?_, ?_, hTrans, hNormal, ?_⟩
  · intro j
    by_cases hj : j = X.normal
    · subst j
      exact (Int.ofNat_le.mpr hMinM).trans (T.orientedParkingClip_normal_lower p)
    · exact (Int.ofNat_le.mpr hMinWidth).trans (T.orientedParkingClip_short_lower shortWidth hWidth p j hj)
  · exact fun j hj => (T.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)
  · have hn := Int.natCast_pos.mpr hReserve
    change B.lower X.normal < X.footprint.lower X.normal ∨ X.footprint.upper X.normal < B.upper X.normal
    exact hFar.imp (by intro h; omega) (by intro h; omega)



variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (key : Fin T.count ↪ ι) (hKey : ∀ p, key p ∈ I)
    (slack rawBound : ℕ) (hRoom : rawBound + (M : ℕ) + 2 * slack ≤ side)
    (hSlack : gap ≤ slack) (hBound : upper ≤ rawBound)
    (hNest : ∀ p, (T.footprint p).IsNestedIn B)
    (hAvoid : ∀ p q, q.1 ∈ I → Disjoint (T.footprint p).finsetCells (L.box q).finsetCells)









end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.orientedParkingClip_ordinaryRod_p2mProof_499bb136e085 := @ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.orientedParkingClip_ordinaryRod_p2mProof_499bb136e085
