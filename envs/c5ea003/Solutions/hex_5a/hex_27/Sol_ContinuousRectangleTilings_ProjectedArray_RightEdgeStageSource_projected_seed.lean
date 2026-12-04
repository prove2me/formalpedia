-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource.projected_seed
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:24:19.564852+00:00
-- url     : https://prove2.me/submissions/ff6d250b-33a4-4ee1-87a7-561758ebc22f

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
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Right-edge seeds are derived from real positive local stage
certificates.  Neither projected positivity nor a waiting stage is a
constructor hypothesis.  The streamless branch retains original birth
atoms and previously stored stationary array columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical





namespace RightEdgeStageSource

theorem projected_seed_p2mProof_1c4c07bc1220 {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {base : Finset (Site 3)} {world : Finset (Site 4)}
    {output : ArrayBoundary P movie scale} {edge : ℤ}
    (H : RightEdgeStageSource M base world output edge) :
    let physical := maskedMovieSlice movie (edge - 1) world base
    physical ⊆ base ∧ output.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ output.footprintSupport)) := by
  intro physical
  cases H with
  | constant held lo height hp he stage phase =>
      have hz : lo ≤ edge - 1 ∧ edge - 1 < lo + (height : ℤ) := by
        have hh := Int.natCast_pos.mpr hp
        omega
      have hRead := projectedRegionSlice_clippedSlab movie (edge - 1) lo height world base hz
      obtain ⟨hPhys, hFit, hPos⟩ := stage.constantInventory_slice_positive (edge - 1) hz physical hRead
      rw [phase.footprintSupport_eq] at hFit hPos
      exact ⟨hPhys, hFit, hPos⟩
  | strict input held lo height hp he stage hi ho phase =>
      have hz : lo ≤ edge - 1 ∧ edge - 1 < lo + (height : ℤ) := by
        have hh := Int.natCast_pos.mpr hp
        omega
      have hRead : projectedRegionSlice movie (lo + (height : ℤ) - 1)
          (world ∩ extrudedRegion movie lo height base) = physical := by
        rw [he]
        exact projectedRegionSlice_clippedSlab movie (edge - 1) lo height world base hz
      obtain ⟨hPhys, hFit, hPos⟩ := stage.outgoingSlice_positive hp hi ho physical hRead
      rw [phase.footprintSupport_eq] at hFit hPos
      exact ⟨hPhys, hFit, hPos⟩
  | streamless_birth stored born lo height hp he stage hBorn hStored hClear hSupport =>
      let z := lo + (height : ℤ) - 1
      have hz : lo ≤ z ∧ z < lo + (height : ℤ) := by
        have hh := Int.natCast_pos.mpr hp
        dsimp only [z]
        omega
      have hPhysRead : projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) = physical := by
        have hz' : z = edge - 1 := by dsimp only [z]; omega
        rw [hz']
        exact projectedRegionSlice_clippedSlab movie (edge - 1) lo height world base (hz' ▸ hz)
      have hStoredRead : projectedRegionSlice movie z (extrudedRegion movie lo height stored.footprintSupport) =
          stored.footprintSupport := by
        ext x
        exact (mem_projectedRegionSlice_extrudedRegion movie lo z height stored.footprintSupport x).trans (and_iff_right hz)
      have hRead : projectedRegionSlice movie z ((world ∩ extrudedRegion movie lo height base) ∪
          extrudedRegion movie lo height stored.footprintSupport) = physical ∪ stored.footprintSupport := by
        have hUnion : projectedRegionSlice movie z ((world ∩ extrudedRegion movie lo height base) ∪
            extrudedRegion movie lo height stored.footprintSupport) =
              projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) ∪
                projectedRegionSlice movie z (extrudedRegion movie lo height stored.footprintSupport) := by
          ext x
          simp only [mem_projectedRegionSlice, Finset.mem_union]
        rw [hUnion, hPhysRead, hStoredRead]
      obtain ⟨hAll, hBornFit, hPositive⟩ := stage.outgoingSlice_positive hp
        (by simp [ArrayBoundary.empty]) hBorn (physical ∪ stored.footprintSupport) hRead
      have hStoredFit : stored.footprintSupport ⊆ base \ physical := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨hStored hx, ?_⟩
        intro hxP
        have hxW : x ∈ projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) := by rwa [hPhysRead]
        have hxS : x ∈ projectedRegionSlice movie z (extrudedRegion movie lo height stored.footprintSupport) := by rwa [hStoredRead]
        exact Finset.disjoint_left.mp hClear ((mem_projectedRegionSlice movie z _ x).mp hxW)
          ((mem_projectedRegionSlice movie z _ x).mp hxS)
      have hOutputFit : output.footprintSupport ⊆ base \ physical := by
        rw [hSupport]
        refine Finset.union_subset hStoredFit ?_
        intro x hx
        have hb := Finset.mem_sdiff.mp (hBornFit hx)
        exact Finset.mem_sdiff.mpr ⟨hb.1, fun hxP => hb.2 (Finset.mem_union_left _ hxP)⟩
      have hRegion : base \ ((physical ∪ stored.footprintSupport) ∪ born.footprintSupport) =
          base \ (physical ∪ output.footprintSupport) := by rw [hSupport, Finset.union_assoc]
      rw [hRegion] at hPositive
      exact ⟨Finset.subset_union_left.trans hAll, hOutputFit, hPositive⟩

end RightEdgeStageSource

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource.projected_seed_p2mProof_1c4c07bc1220 := @ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource.projected_seed_p2mProof_1c4c07bc1220
