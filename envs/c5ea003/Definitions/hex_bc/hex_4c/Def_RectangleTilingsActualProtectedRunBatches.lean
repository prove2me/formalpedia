-- Prove2me | Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
-- name    : RectangleTilingsActualProtectedRunBatches
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:50:45.9522+00:00
-- url     : https://prove2.me/theorems/bc4c06e6-be6e-5db5-a7b1-f844c2879ed9
-- title:
--   RectangleTilingsActualProtectedRunBatches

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Use the chosen split-aware sources at their actual event owners. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
    (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
        (S.band (S.assign r)) (direction (S.assign r)))



def protectedRunSourceRegion (b : Finset (PhysicalMovieEvent ι)) : Finset (Site 4) :=
  (S.orientedSourceGroup b).biUnion fun r => (Q r).packet.ports



def protectedRunSourceBatch_withBound (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
    (b : Finset (PhysicalMovieEvent ι)) :
    LiteralMoviePorts M movie (if direction b then (S.band b).upper else (S.band b).lower)
      upper (I.card * K) (direction b) (S.protectedRunSourceRegion direction Q b) := by
  let runs := S.orientedSourceGroup b
  let ξ := Σ r : ↥runs, Fin (Q r.val).packet.count
  let e : Fin (Fintype.card ξ) ≃ ξ := (Fintype.equivFin ξ).symm
  let box (p : Fin (Fintype.card ξ)) := (Q (e p).1.val).packet.port (e p).2
  let normal (p : Fin (Fintype.card ξ)) := (physicalRunAxis (e p).1.val).val
  have hCount : Fintype.card ξ ≤ I.card * K := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _r : ↥runs, K := Finset.sum_le_sum (fun r _ => (Q r.val).packet.count_le)
      _ = runs.card * K := by simp
      _ ≤ _ := Nat.mul_le_mul_right K (S.orientedSourceGroup_card_le b)
  have hOwner (p : Fin (Fintype.card ξ)) : S.assign (e p).1.val = b :=
    (Finset.mem_filter.mp (e p).1.property).2
  refine ⟨Fintype.card ξ, hCount, box, normal, (fun p => (physicalRunAxis (e p).1.val).property),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ((Q (e p).1.val).normal_periodic (e p).2).1
  · intro p
    exact ((Q (e p).1.val).normal_periodic (e p).2).2
  · intro p j hj
    exact ⟨(Int.natCast_pos.mpr ha).trans_le ((Q (e p).1.val).packet.port_minimum (e p).2 j hj),
      hWidth (e p).1.val (e p).2 j hj⟩
  · intro p
    have h := (Q (e p).1.val).on_face (e p).2
    change (if direction (S.assign (e p).1.val) then (box p).upper movie else (box p).lower movie) =
      (if direction (S.assign (e p).1.val) then (S.band (S.assign (e p).1.val)).upper
        else (S.band (S.assign (e p).1.val)).lower) at h
    simpa only [hOwner p] using h
  · intro p q hpq
    have hs : Pairwise fun s t : ξ => Disjoint ((Q s.1.val).packet.port s.2).finsetCells
        ((Q t.1.val).packet.port t.2).finsetCells := by
      rintro ⟨r, j⟩ ⟨s, k⟩ hne
      by_cases hr : r = s
      · subst s
        exact (Q r.val).packet.port_disjoint (fun h => hne (by cases h; rfl))
      · exact (hDis (fun he => hr (Subtype.ext he))).mono
          ((Q r.val).packet.port_in_reserve j) ((Q s.val).packet.port_in_reserve k)
    exact hs (e.injective.ne hpq)
  · ext x
    constructor
    · intro hx
      obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨(e p).1.val, (e p).1.property,
        Finset.mem_biUnion.mpr ⟨(e p).2, Finset.mem_univ _, hx⟩⟩
    · intro hx
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨⟨r, hr⟩, p⟩, Finset.mem_univ _, ?_⟩
      dsimp only [box]
      exact (congrArg (fun s : ξ => x ∈ ((Q s.1.val).packet.port s.2).finsetCells)
        (e.apply_symm_apply ⟨⟨r, hr⟩, p⟩)).mpr hx




end ScheduledDirectionalMovie

end ContinuousRectangleTilings


