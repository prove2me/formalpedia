-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.guardedArrayStripCore_positive_rims
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:02:42.425325+00:00
-- url     : https://prove2.me/submissions/846f330f-06ee-4695-abb7-a5c0622a8554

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
import Definitions.hex_26.hex_0b.Def_RectangleTilingsGuardedArrayStripCore
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Cut periodic guard bands out of an array row and positively restore them
after the interior has emitted its literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open HalfOpenLatticeBox















theorem guardedArrayStripCore_positive_rims_p2mProof_3fc0a4541c94 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (start : ℤ) (H : ℕ) (hH : (M : ℕ) ∣ H)
    (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ) (hRim : (M : ℤ) ∣ (rim : ℤ))
    (hB : ∀ j, B.lower j ≤ B.upper j) (hWidth : 2 * (rim : ℤ) ≤ B.upper axis - B.lower axis)
    (hDiv : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (extrudedRegion movie start H (B.finsetCells \ (guardedArrayStripCore B axis rim).finsetCells)) := by
  classical
  obtain ⟨R, hR, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  have hpR : deleteAxisBox movie R ∈ deleteAxisPalette P movie :=
    Finset.mem_image.mpr ⟨R, hR, rfl⟩
  let S : ↥(deleteAxisPalette P movie) := ⟨deleteAxisBox movie R, hpR⟩
  have hS (j : Fin 3) : (S.val j : ℤ) ∣ (M : ℤ) := by
    have hd := hM R hR (movie.succAbove j)
    exact_mod_cast hd
  let a := B.lower axis
  let b := B.lower axis + (rim : ℤ)
  let c := B.upper axis - (rim : ℤ)
  let d := B.upper axis
  have hr : (0 : ℤ) ≤ (rim : ℤ) := Int.natCast_nonneg _
  have hab : a ≤ b := by dsimp only [a, b]; omega
  have hbc : b ≤ c := by dsimp only [b, c]; omega
  have hcd : c ≤ d := by dsimp only [c, d]; omega
  have slab (u v : ℤ) (huv : u ≤ v) (hPer : (M : ℤ) ∣ v - u) :
      FiniteRegionTiling P (extrudedRegion movie start H (B.axisSlab axis u v).finsetCells) := by
    rw [extrudedRegion_box]
    obtain ⟨T, _, hDis, hCov⟩ := exists_extrudedCarrierGridTiling P movie start H
      (fun R hR => (hM R hR movie).trans hH) S (B.axisSlab axis u v)
      (fun j => by
        by_cases hj : j = axis
        · subst j; simpa only [axisSlab, Function.update_self] using huv
        · simpa only [axisSlab, Function.update_of_ne hj] using hB j)
      (fun j => (hS j).trans (by
        by_cases hj : j = axis
        · subst j; simpa only [axisSlab, Function.update_self] using hPer
        · simpa only [axisSlab, Function.update_of_ne hj] using hDiv j))
    exact ⟨T, hDis, hCov⟩
  have hl : (M : ℤ) ∣ b - a := by simpa only [a, b, add_sub_cancel_left] using hRim
  have hh : (M : ℤ) ∣ d - c := by simpa only [c, d, sub_sub_cancel] using hRim
  have hSplit : B.finsetCells \ (guardedArrayStripCore B axis rim).finsetCells =
      (B.axisSlab axis a b).finsetCells ∪ (B.axisSlab axis c d).finsetCells := by
    ext u
    have hu := B.mem_axisSlab_finsetCells axis a d u
    rw [show B.axisSlab axis a d = B from B.axisSlab_eq_self axis] at hu
    simp only [guardedArrayStripCore, Finset.mem_sdiff, Finset.mem_union, mem_axisSlab_finsetCells, hu]
    change (_ ∧ ¬ (b ≤ u axis ∧ u axis < c ∧ _)) ↔ _
    constructor
    · rintro ⟨⟨ha, hd, hOther⟩, h⟩
      by_cases hb : u axis < b
      · exact Or.inl ⟨ha, hb, hOther⟩
      · exact Or.inr ⟨by by_contra hc; exact h ⟨le_of_not_gt hb, lt_of_not_ge hc, hOther⟩, hd, hOther⟩
    · rintro (⟨ha, hb, hOther⟩ | ⟨hc, hd, hOther⟩)
      · exact ⟨⟨ha, hb.trans_le (hbc.trans hcd), hOther⟩, fun h => (not_lt_of_ge h.1) hb⟩
      · exact ⟨⟨hab.trans (hbc.trans hc), hd, hOther⟩, fun h => (not_lt_of_ge hc) h.2.1⟩
  have hDis : Disjoint (B.axisSlab axis a b).finsetCells (B.axisSlab axis c d).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge (hbc.trans ((B.mem_axisSlab_finsetCells axis c d u).mp hv).1))
      ((B.mem_axisSlab_finsetCells axis a b u).mp hu).2.1
  have hUnion : extrudedRegion movie start H ((B.axisSlab axis a b).finsetCells ∪
      (B.axisSlab axis c d).finsetCells) =
      extrudedRegion movie start H (B.axisSlab axis a b).finsetCells ∪
      extrudedRegion movie start H (B.axisSlab axis c d).finsetCells := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hSplit, hUnion]
  exact (slab a b hab hl).union (slab c d hcd hh) (extrudedRegion_disjoint movie start H hDis)

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.guardedArrayStripCore_positive_rims_p2mProof_3fc0a4541c94 := @ContinuousRectangleTilings.ProjectedArray.guardedArrayStripCore_positive_rims_p2mProof_3fc0a4541c94
