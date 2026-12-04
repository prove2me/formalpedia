-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.exists_of_placed
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:57:24.557642+00:00
-- url     : https://prove2.me/submissions/f4a28050-2271-4bd6-b6f1-9c5a02c0d2d6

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
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Phase-matched composition of literal four-dimensional array stages. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray





namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



























/-- Keep the same literal array prisms when changing their indexing from
an arbitrary finite table to the carrier keys used for stage joins. -/
theorem exists_of_placed_p2mProof_49d408b5aa0b {ι : Type*} (I : Finset ι) (arrays : ι → Atom P) (hScale : 0 < scale)
    (hSep : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (arrays p) scale).finsetCells)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = I.card ∧
      (∀ p ∈ I, ((arrays p).tile, (arrays p).anchor) ∈ A.carriers ∧
        A.atom ((arrays p).tile, (arrays p).anchor) = arrays p) ∧
      (∀ start, A.below start = arrayInputPrefix I movie scale start arrays) ∧
      (∀ start H, A.above start H = arrayOutputTail I movie scale start H arrays) ∧
      (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = arrays j) := by
  classical
  let key (p : ι) : ArrayCarrier P := ((arrays p).tile, (arrays p).anchor)
  have hPositive (p : ι) : (arrays p).anchor ∈ (arrayFootprint movie (arrays p) scale).finsetCells := by
    apply ((arrayFootprint movie (arrays p) scale).mem_finsetCells_iff _).mpr
    intro j
    have hWidth : (0 : ℤ) < ((scale * (deleteAxisBox movie (arrays p).tile.val j : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie (arrays p).tile.val j).pos
    change (arrays p).anchor j ≤ (arrays p).anchor j ∧
      (arrays p).anchor j < (arrays p).anchor j + ((scale * (deleteAxisBox movie (arrays p).tile.val j : ℕ) : ℕ) : ℤ)
    exact ⟨le_rfl, by omega⟩
  have hKey : Set.InjOn key (I : Set ι) := by
    intro p hp q hq he
    by_contra hn
    have ht : (arrays p).tile = (arrays q).tile := congrArg Prod.fst he
    have ha : (arrays p).anchor = (arrays q).anchor := congrArg Prod.snd he
    have hF : arrayFootprint movie (arrays p) scale = arrayFootprint movie (arrays q) scale := by
      simp only [arrayFootprint, ht, ha]
    have hm : (arrays p).anchor ∈ (arrayFootprint movie (arrays q) scale).finsetCells := by
      rw [← hF]
      exact hPositive p
    exact Finset.disjoint_left.mp (hSep hp hq hn) (hPositive p) hm
  let carriers := I.image key
  let height (c : ArrayCarrier P) := if h : ∃ p ∈ I, key p = c then (arrays h.choose).height else 0
  let A : ArrayBoundary P movie scale := ⟨carriers, height, by
    intro p hp q hq hn
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, hqj⟩ := Finset.mem_image.mp hq
    rw [← hpi, ← hqj]
    exact hSep hi hj (fun h => hn (hpi.symm.trans ((congrArg key h).trans hqj)))⟩
  have hAtom (p : ι) (hp : p ∈ I) : A.atom (key p) = arrays p := by
    have hFound : ∃ q ∈ I, key q = key p := ⟨p, hp, rfl⟩
    have hEq : hFound.choose = p := hKey hFound.choose_spec.1 hp hFound.choose_spec.2
    apply Atom.ext
    · rfl
    · rfl
    · change height (key p) = _
      unfold height
      rw [dif_pos hFound, hEq]
  have hRead (U : Atom P → Finset (Site 4)) :
      A.carriers.biUnion (fun c => U (A.atom c)) = I.biUnion (fun p => U (arrays p)) := by
    ext u
    constructor
    · intro hu
      obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      rw [hAtom p hp] at hu
      exact Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨key p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [hAtom p hp]
      exact hu
  refine ⟨A, Finset.card_image_of_injOn hKey, fun p hp => ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hAtom p hp⟩, ?_, ?_, ?_⟩
  · intro start
    exact hRead (fun x => extrudedRegion movie start x.height (arrayFootprint movie x scale).finsetCells)
  · intro start H
    exact hRead (fun x => extrudedRegion movie (start + (x.height : ℤ)) (H - x.height)
      (arrayFootprint movie x scale).finsetCells)
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨j, hj, hAtom j hj⟩

end ArrayBoundary



namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}











end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.exists_of_placed_p2mProof_49d408b5aa0b := @ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.exists_of_placed_p2mProof_49d408b5aa0b
