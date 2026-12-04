-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_stretchedLiteralAtoms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:10:45.417482+00:00
-- url     : https://prove2.me/submissions/866d4f65-0910-4c31-b383-c210f02bc51c

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings



theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction





end ContinuousRectangleTilings.SingleHoleContraction

end

/-! Wide shoulders for the exact finite cohort array without altering its surrounding marked cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings







end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators

/-- Restore the actual atoms after stretching only their adjacent
shoulders. Their anchored tile, height, and period charge are literal. -/
theorem exists_stretchedLiteralAtoms_p2mProof_5787cba0982a
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {compact room : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input compact scale gap front bound)
    (hScale : Nat.ModEq (M : ℕ) scale 1)
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j x, f j x ≡ x [ZMOD (M : ℤ)])
    (hRoom : (stretchedLatticeBox f compact).IsNestedIn room)
    (hWidth : ∀ p j, let R := arrayFootprint movie (X.array p) scale
      f j (R.upper j) - f j (R.lower j) = R.upper j - R.lower j) :
    ∃ Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound,
      ∃ hCount : Y.count = X.count,
        ∀ p, arrayFootprint movie (Y.array p) scale =
          stretchedLatticeBox f (arrayFootprint movie (X.array (Fin.cast hCount p)) scale) := by
  classical
  let old (p : Fin X.count) := arrayFootprint movie (X.array p) scale
  let moved (p : Fin X.count) : Atom P := { X.array p with anchor := fun j => f j ((old p).lower j) }
  let new (p : Fin X.count) := arrayFootprint movie (moved p) scale
  have hNew (p : Fin X.count) : new p = stretchedLatticeBox f (old p) := by
    apply HalfOpenLatticeBox.ext
    · rfl
    · funext j
      have ho := arrayFootprint_width movie (X.array p) scale j
      have hn := arrayFootprint_width movie (moved p) scale j
      have hf := hWidth p j
      change (old p).upper j - (old p).lower j = _ at ho
      change (new p).upper j - f j ((old p).lower j) = _ at hn
      change f j ((old p).upper j) - f j ((old p).lower j) = (old p).upper j - (old p).lower j at hf
      change (new p).upper j = f j ((old p).upper j)
      exact (sub_left_inj).mp (hn.trans (ho.symm.trans hf.symm))
  have hMargins (p : Fin X.count) (j : Fin 3) :
      room.lower j + (gap : ℤ) ≤ (new p).lower j ∧ (new p).upper j + (gap : ℤ) ≤ room.upper j := by
    rw [hNew p]
    obtain ⟨hl, hu⟩ := X.clearance p j
    change compact.lower j + (gap : ℤ) ≤ (old p).lower j at hl
    change (old p).upper j + (gap : ℤ) ≤ compact.upper j at hu
    have hn := Int.natCast_nonneg gap
    have hL := intervalLength_le_of_strictMono _ (hMono j)
      ((le_add_of_nonneg_right hn).trans hl)
    have hU := intervalLength_le_of_strictMono _ (hMono j)
      ((le_add_of_nonneg_right hn).trans hu)
    have hR := hRoom j
    change room.lower j ≤ f j (compact.lower j) ∧ _ ∧ f j (compact.upper j) ≤ room.upper j at hR
    change room.lower j + (gap : ℤ) ≤ f j ((old p).lower j) ∧ f j ((old p).upper j) + (gap : ℤ) ≤ room.upper j
    exact ⟨by omega, by omega⟩
  have hPair (p q : Fin X.count) (hn : p ≠ q) : (new p).SeparatedBy (new q) (gap : ℤ) := by
    obtain ⟨j, hp | hp⟩ := X.separated p q hn
    · have h0 := Int.natCast_nonneg gap
      have hWidth := intervalLength_le_of_strictMono _ (hMono j) ((le_add_of_nonneg_right h0).trans hp)
      rw [hNew p, hNew q]
      refine ⟨j, Or.inl ?_⟩
      change f j ((old p).upper j) + (gap : ℤ) ≤ f j ((old q).lower j)
      change (old p).upper j + (gap : ℤ) ≤ (old q).lower j at hp
      change (old q).lower j - (old p).upper j ≤ f j ((old q).lower j) - f j ((old p).upper j) at hWidth
      omega
    · have h0 := Int.natCast_nonneg gap
      have hWidth := intervalLength_le_of_strictMono _ (hMono j) ((le_add_of_nonneg_right h0).trans hp)
      rw [hNew p, hNew q]
      refine ⟨j, Or.inr ?_⟩
      change f j ((old q).upper j) + (gap : ℤ) ≤ f j ((old p).lower j)
      change (old q).upper j + (gap : ℤ) ≤ (old p).lower j at hp
      change (old p).lower j - (old q).upper j ≤ f j ((old p).lower j) - f j ((old q).upper j) at hWidth
      omega
  have hDis (R : Fin X.count → HalfOpenLatticeBox 3)
      (h : ∀ p q, p ≠ q → (R p).SeparatedBy (R q) (gap : ℤ)) :
      (↑(Finset.univ : Finset (Fin X.count)) : Set (Fin X.count)).PairwiseDisjoint (fun p => (R p).finsetCells) :=
    fun p _ q _ hn => (h p q hn).disjoint_finsetCells (Int.natCast_nonneg gap)
  have hSum : finiteRegionCharge (periodPalette M) (Finset.univ.biUnion fun p => (new p).finsetCells) =
      finiteRegionCharge (periodPalette M) X.region := by
    unfold finiteRegionCharge PhysicalCohortArrayPattern.region
    rw [Finset.sum_biUnion (hDis new hPair), Finset.sum_biUnion (hDis old X.separated)]
    apply Finset.sum_congr rfl
    intro p _
    change finiteRegionCharge (periodPalette M) (new p).finsetCells =
      finiteRegionCharge (periodPalette M) (old p).finsetCells
    rw [show new p = arrayFootprint movie (moved p) scale from rfl,
      show old p = arrayFootprint movie (X.array p) scale from rfl,
      arrayFootprint_charge M movie (moved p) scale hScale,
      arrayFootprint_charge M movie (X.array p) scale hScale]
    exact footprintCharge_anchor_congr M movie (X.array p) _ (fun j => hPhase j ((old p).lower j))
  let Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound :=
    ⟨X.count, X.count_le, moved, X.height, hMargins, hPair,
      FiniteRegionTiling.biUnion _ _ (hDis new hPair) (fun p _ => arrayFootprint_positive movie (moved p) scale),
      hSum.trans X.periodCharge⟩
  exact ⟨Y, rfl, hNew⟩



end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_stretchedLiteralAtoms_p2mProof_5787cba0982a := @ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_stretchedLiteralAtoms_p2mProof_5787cba0982a
