-- Prove2me | Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
-- name    : RectangleTilingsStationaryArrayHold
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:39:31.966489+00:00
-- url     : https://prove2.me/theorems/ebc973d9-f89e-5338-b044-c596d04bb01c
-- title:
--   RectangleTilingsStationaryArrayHold

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins

/-! Hold exact array carriers through a stationary physical slab. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

namespace ArrayBoundary

def footprintSupport (A : ArrayBoundary P movie scale) : Finset (Site 3) :=
  A.carriers.biUnion fun p => (arrayFootprint movie (A.atom p) scale).finsetCells

/-- Literal incoming prefixes and outgoing tails partition the full
unchanged carrier columns when every boundary height fits the slab. -/
theorem below_union_above_eq_full_support (A : ArrayBoundary P movie scale)
    (start : ℤ) (height : ℕ) (hFits : ∀ p ∈ A.carriers, A.height p ≤ height) :
    A.below start ∪ A.above start height = extrudedRegion movie start height A.footprintSupport := by
  have hUnion : A.below start ∪ A.above start height = A.carriers.biUnion (fun p =>
      extrudedRegion movie start (A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells ∪
      extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p)
        (arrayFootprint movie (A.atom p) scale).finsetCells) := by
    ext u
    simp only [below, above, arrayInputPrefix, arrayOutputTail, Finset.mem_union, Finset.mem_biUnion]
    aesop
  rw [hUnion]
  unfold footprintSupport
  rw [extrudedRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := (extrudedRegion_append movie (arrayFootprint movie (A.atom p) scale).finsetCells
    start (A.height p) (height - A.height p)).2
  simpa only [Nat.add_sub_of_le (hFits p hp)] using h

def periodicRepresentative (A : ArrayBoundary P movie scale) (M : ℕ+) : ArrayBoundary P movie scale :=
  { A with height := fun p => A.height p % (M : ℕ) }

theorem periodicRepresentative_phase (A : ArrayBoundary P movie scale) (M : ℕ+) :
    PhaseMatched (M : ℕ) A (A.periodicRepresentative M) := by
  refine ⟨rfl, ?_⟩
  intro p _
  change Nat.ModEq (M : ℕ) (A.height p) (A.height p % (M : ℕ))
  simp only [Nat.ModEq, Nat.mod_mod]

theorem periodicRepresentative_footprintSupport (A : ArrayBoundary P movie scale) (M : ℕ+) :
    (A.periodicRepresentative M).footprintSupport = A.footprintSupport := rfl

end ArrayBoundary

namespace PositiveArrayStage

/-- A projected positive filler around the full actual array support
gives a stationary stage with the same array boundary on both sides.
Every carrier key, anchor and boundary height is preserved literally. -/
theorem constantInventory_of_projected_tiling (M : ℕ+) (A : ArrayBoundary P movie scale)
    (base physical : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hPhysical : physical ⊆ base) (hA : A.Fits (base \ physical) height)
    (hTile : FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ A.footprintSupport))) :
    PositiveArrayStage base A A (extrudedRegion movie start height physical) start height := by
  have hFit : A.Fits base height := fun p hp =>
    ⟨(hA p hp).1, (hA p hp).2.trans Finset.sdiff_subset⟩
  have hFull := A.below_union_above_eq_full_support start height (fun p hp => (hA p hp).1)
  refine ⟨hFit, hFit, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hLeft := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hRight := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hRight.1) hLeft.2.1
    · exact Finset.disjoint_left.mp (A.disjoint hp hq he) hLeft.2.2 hRight.2.2
  · rw [hFull]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hp := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
    have hf := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
    obtain ⟨p, hpc, hFoot⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_sdiff.mp ((hA p hpc).2 hFoot)).2 hp
  · rw [hFull]
    have hPositive := hTile.extruded movie start height (fun R hR => (hM R hR).trans hPeriod)
    have he : extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport)) =
        extrudedRegion movie start height base \
          (extrudedRegion movie start height physical ∪ extrudedRegion movie start height A.footprintSupport) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
      tauto
    exact he ▸ hPositive





end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray


