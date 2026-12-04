-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_inwardRegularCombShelves
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:08:56.467679+00:00
-- url     : https://prove2.me/submissions/ef9fc97f-21ab-4c07-8765-15d4771bb50d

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select actual deck and spine intervals in a possibly unaligned ambient box. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual grid enclosure leaves one common interior fat margin.
The deck and spine run in the uppermost reserved grid levels. Their
finite label capacities follow from literal endpoint spacing. -/
theorem exists_inwardRegularCombShelves_p2mProof_e664881753d3 (B : HalfOpenLatticeBox 3)
    (T fat : ℕ) (reserve : Fin 3 → ℕ) (hT : 0 < T)
    (hWidth : ∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch T ≤ B.upper j - B.lower j) :
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, B.lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
        grid.upper j * gridPitch T + (fat : ℤ) ≤ B.upper j) ∧
      (∀ j, grid.lower j ≤ grid.upper j - (reserve j : ℤ)) ∧
      ∀ p : Site 3,
        (∀ j, B.lower j + (fat : ℤ) + gridPitch T ≤ (placedGridRoom T p).lower j ∧
          (placedGridRoom T p).upper j + (fat : ℤ) + ((reserve j : ℤ) + 1) * gridPitch T ≤ B.upper j) →
        p ∈ grid.cells ∧ ∀ j, p j < grid.upper j - (reserve j : ℤ) := by
  let pitch := gridPitch T
  have hp : 0 < pitch := by dsimp [pitch, gridPitch]; positivity
  let grid : HalfOpenLatticeBox 3 := ⟨fun j => (B.lower j + (fat : ℤ) + pitch - 1) / pitch,
    fun j => (B.upper j - (fat : ℤ)) / pitch⟩
  have hL (j : Fin 3) : B.lower j + (fat : ℤ) ≤ grid.lower j * pitch ∧
      grid.lower j * pitch < B.lower j + (fat : ℤ) + pitch := by
    let x := B.lower j + (fat : ℤ) + pitch - 1
    have hDiv := Int.mul_ediv_add_emod x pitch
    rw [mul_comm pitch (x / pitch)] at hDiv
    have hMod := Int.emod_nonneg x hp.ne'
    have hMod' := Int.emod_lt_of_pos x hp
    change B.lower j + (fat : ℤ) ≤ (x / pitch) * pitch ∧ (x / pitch) * pitch < B.lower j + (fat : ℤ) + pitch
    dsimp only [x] at hDiv hMod hMod' ⊢
    omega
  have hU (j : Fin 3) : B.upper j - (fat : ℤ) - pitch < grid.upper j * pitch ∧
      grid.upper j * pitch + (fat : ℤ) ≤ B.upper j := by
    let x := B.upper j - (fat : ℤ)
    have hDiv := Int.mul_ediv_add_emod x pitch
    rw [mul_comm pitch (x / pitch)] at hDiv
    have hMod := Int.emod_nonneg x hp.ne'
    have hMod' := Int.emod_lt_of_pos x hp
    change B.upper j - (fat : ℤ) - pitch < (x / pitch) * pitch ∧ (x / pitch) * pitch + (fat : ℤ) ≤ B.upper j
    dsimp only [x] at hDiv hMod hMod' ⊢
    omega
  have hCapacity (j : Fin 3) : grid.lower j ≤ grid.upper j - (reserve j : ℤ) := by
    apply (Int.mul_le_mul_right hp).mp
    rw [sub_mul]
    have h := hWidth j
    change 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * pitch ≤ B.upper j - B.lower j at h
    rw [add_mul] at h
    have hLeft := (hL j).2
    have hRight := (hU j).1
    omega
  refine ⟨grid, fun j => ⟨(hL j).1, (hU j).2⟩, hCapacity, ?_⟩
  intro p hSite
  have hSiteL (j : Fin 3) : grid.lower j ≤ p j := by
    apply (Int.mul_le_mul_right hp).mp
    have hl := (hL j).2
    have h := (hSite j).1
    change B.lower j + (fat : ℤ) + pitch ≤ p j * pitch at h
    omega
  have hSiteU (j : Fin 3) : p j < grid.upper j - (reserve j : ℤ) := by
    apply (Int.mul_lt_mul_right hp).mp
    rw [sub_mul]
    have hu := (hU j).1
    have h := (hSite j).2
    change p j * pitch + 3 * (T : ℤ) + (fat : ℤ) + ((reserve j : ℤ) + 1) * pitch ≤ B.upper j at h
    rw [add_mul, one_mul] at h
    have ht := Int.natCast_nonneg T
    omega
  exact ⟨fun j => ⟨hSiteL j, (hSiteU j).trans_le (sub_le_self _ (Int.natCast_nonneg _))⟩, hSiteU⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_inwardRegularCombShelves_p2mProof_e664881753d3 := @ContinuousRectangleTilings.exists_inwardRegularCombShelves_p2mProof_e664881753d3
