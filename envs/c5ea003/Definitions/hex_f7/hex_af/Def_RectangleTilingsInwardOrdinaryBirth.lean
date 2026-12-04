-- Prove2me | Definitions.hex_f7.hex_af.Def_RectangleTilingsInwardOrdinaryBirth
-- name    : RectangleTilingsInwardOrdinaryBirth
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:43:52.858478+00:00
-- url     : https://prove2.me/theorems/f7af9adf-592b-5736-b454-5917431023a0
-- title:
--   RectangleTilingsInwardOrdinaryBirth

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins

/-! Read a checked ordinary birth stage on its literal inward clock and
retain the birth heights of precisely its actual array carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

theorem PositiveArrayStage.replace_heights_of_present_keys
    {input output left right : ArrayBoundary P movie scale} {reserve : Finset (Site 4)}
    {start : ℤ} {height : ℕ} (S : PositiveArrayStage base input output reserve start height)
    (hL : left.carriers = input.carriers) (hR : right.carriers = output.carriers)
    (hLH : ∀ p ∈ left.carriers, left.height p = input.height p)
    (hRH : ∀ p ∈ right.carriers, right.height p = output.height p) :
    PositiveArrayStage base left right reserve start height := by
  have hBelow : left.below start = input.below start := by
    unfold ArrayBoundary.below arrayInputPrefix
    apply Finset.biUnion_congr hL
    intro p hp
    have he : left.atom p = input.atom p := by
      unfold ArrayBoundary.atom
      rw [hLH p hp]
    rw [he]
  have hAbove : right.above start height = output.above start height := by
    unfold ArrayBoundary.above arrayOutputTail
    apply Finset.biUnion_congr hR
    intro p hp
    have he : right.atom p = output.atom p := by
      unfold ArrayBoundary.atom
      rw [hRH p hp]
    rw [he]
  refine ⟨?_, ?_, S.reserveSubset, ?_, ?_, ?_⟩
  · intro p hp
    have hf := S.inputFits p (hL ▸ hp)
    exact ⟨(hLH p hp).trans_le hf.1, hf.2⟩
  · intro p hp
    have hf := S.outputFits p (hR ▸ hp)
    exact ⟨(hRH p hp).trans_le hf.1, hf.2⟩
  · rw [hBelow, hAbove]
    exact S.boundaryDisjoint
  · rw [hBelow, hAbove]
    exact S.reserveDisjoint
  · rw [hBelow, hAbove]
    exact S.positive

theorem PositiveArrayStage.inward_of_backward_birth (V : EventInterval)
    (physical ports : Finset (Site 4)) (stationary : Finset (Site 3))
    (born : ArrayBoundary P movie scale) (hBorn : ∀ p ∈ born.carriers, born.height p ≤ V.width)
    (hStage : PositiveArrayStage base (born.reflectHeight V.width) (ArrayBoundary.empty P movie scale)
      (((physical ∩ extrudedRegion movie V.lower V.width base) ∪
        extrudedRegion movie V.lower V.width stationary) ∪ ports) V.lower V.width) :
    let W := V.movieOriented false
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (((reflectRegion movie 0 physical ∩ extrudedRegion movie W.lower W.width base) ∪
        extrudedRegion movie W.lower W.width stationary) ∪ reflectRegion movie 0 ports) W.lower W.width := by
  intro W
  have hWidth : W.width = V.width := V.movieOriented_width false
  have hStart : 0 - (V.lower + (V.width : ℤ)) = W.lower := by
    have h := V.width_cast
    change 0 - (V.lower + (V.width : ℤ)) = -V.upper
    omega
  have h := (hStage.reflect 0).replace_heights_of_present_keys
    (left := ArrayBoundary.empty P movie scale) (right := born) rfl rfl
    (fun p hp => (Finset.notMem_empty p hp).elim)
    (fun p hp => (Nat.sub_sub_self (hBorn p hp)).symm)
  have hInter (R T : Finset (Site 4)) : reflectRegion movie 0 (R ∩ T) =
      reflectRegion movie 0 R ∩ reflectRegion movie 0 T := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  rw [reflectRegion_union, reflectRegion_union, hInter, reflectRegion_movie_extruded,
    reflectRegion_movie_extruded, hStart] at h
  simpa only [hWidth] using h



end ContinuousRectangleTilings.ProjectedArray


