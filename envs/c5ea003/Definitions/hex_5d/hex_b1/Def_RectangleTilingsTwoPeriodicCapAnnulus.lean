-- Prove2me | Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
-- name    : RectangleTilingsTwoPeriodicCapAnnulus
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:57:41.64577+00:00
-- url     : https://prove2.me/theorems/5db158cf-0431-5ed8-9307-607c4006ab69
-- title:
--   RectangleTilingsTwoPeriodicCapAnnulus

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore neutral cap reservations through the actual cap height.
The inner box, outer face increments, and all annular pieces have the
same two periodic transverse directions. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positive_twoPeriodicCapAnnulus_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (movie : Fin 4) (start : ℤ) (height : ℕ)
      (outer inner : HalfOpenLatticeBox 3) (i j : Fin 3),
      cutoff ≤ height → i ≠ j → inner.IsNestedIn outer →
      (∀ k, (cutoff : ℤ) ≤ inner.upper k - inner.lower k) →
      (∀ k b, let z := annularGridInterval outer inner k (some b)
        z.2 - z.1 = 0 ∨ (cutoff : ℤ) ≤ z.2 - z.1) →
      (∀ k, k = i ∨ k = j → ∀ c : Option Bool, let z := annularGridInterval outer inner k c
        (M : ℤ) ∣ z.2 - z.1) →
      FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro movie start height outer inner i j hHeight hij hNest hWidth hGap hPeriod
  rw [← annularGridCells_cover hNest, extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro a ha b hb hab
    exact extrudedRegion_disjoint _ _ _ (annularGridCells_pairwiseDisjoint hNest ha hb hab)
  · intro c hc
    have hPos := ((mem_annularGridChoices outer inner c).mp hc).1
    rw [extrudedRegion_box]
    apply fill
    · intro k
      obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
      · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
          Int.ofNat_le.mpr hHeight
      · simp only [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
        have hPositive := hPos l
        change (annularGridInterval outer inner l (c l)).1 <
          (annularGridInterval outer inner l (c l)).2 at hPositive
        change (cutoff : ℤ) ≤ (annularGridInterval outer inner l (c l)).2 -
          (annularGridInterval outer inner l (c l)).1
        cases e : c l with
        | none => exact hWidth l
        | some b =>
          rw [e] at hPositive
          rcases hGap l b with hz | hw
          · omega
          · exact hw
    · refine ⟨movie.succAbove i, movie.succAbove j,
        fun he => hij (Fin.succAbove_right_injective he), ?_, ?_⟩
      · simpa only [extrudedBox_transverse_upper, extrudedBox_transverse_lower] using hPeriod i (Or.inl rfl) (c i)
      · simpa only [extrudedBox_transverse_upper, extrudedBox_transverse_lower] using hPeriod j (Or.inr rfl) (c j)



end ContinuousRectangleTilings


