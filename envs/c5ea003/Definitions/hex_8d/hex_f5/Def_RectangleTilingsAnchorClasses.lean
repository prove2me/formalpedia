-- Prove2me | Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
-- name    : RectangleTilingsAnchorClasses
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:34:29.247099+00:00
-- url     : https://prove2.me/theorems/8df5db31-ad83-500b-a0e6-82a365ba2ff0
-- title:
--   RectangleTilingsAnchorClasses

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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Aligned anchor classes with a uniform fringe profile

A rectangular index block of grid positions is grouped geometrically.
On each axis either there is a single position, or the retained fringe
fills one complete grid step. Under exactly this condition the disjoint
union of the copies is one contiguous rectangle. This supplies the
geometric input to the bounded core-and-rods compression.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

structure AlignedAnchorClass (d : ℕ) where
  origin : Site d
  step : Box d
  fringe : Box d
  count : Box d
  stationary_or_full : ∀ i, (count i : ℕ) = 1 ∨ fringe i = step i

namespace AlignedAnchorClass

variable {d : ℕ} (C : AlignedAnchorClass d)

def copyAnchor (t : Offset C.count) : Site d :=
  fun i => C.origin i + ((t i).val : ℤ) * (C.step i : ℤ)

def copyBox (t : Offset C.count) : HalfOpenLatticeBox d :=
  runGeometryBox (C.copyAnchor t) (fun i => (C.fringe i : ℕ))

def assembledBox : HalfOpenLatticeBox d :=
  runGeometryBox C.origin (fun i => (C.fringe i : ℕ) * (C.count i : ℕ))

theorem indexStep_eq_fringe (t : Offset C.count) (i : Fin d) :
    ((t i).val : ℤ) * (C.step i : ℤ) = ((t i).val : ℤ) * (C.fringe i : ℤ) := by
  rcases C.stationary_or_full i with hone | hfull
  · have ht : (t i).val = 0 := by have hi := (t i).isLt; omega
    simp only [ht, Nat.cast_zero, zero_mul]
  · rw [hfull]

theorem copyBox_subset (t : Offset C.count) : (C.copyBox t).cells ⊆ C.assembledBox.cells := by
  intro u hu i
  have hi := hu i
  change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at hi
  rw [C.indexStep_eq_fringe t i] at hi
  have ht : ((t i).val : ℤ) + 1 ≤ (C.count i : ℤ) := by exact_mod_cast (t i).isLt
  have ht0 : 0 ≤ ((t i).val : ℤ) := Nat.cast_nonneg _
  have hw0 : 0 ≤ (C.fringe i : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right ht hw0
  change C.origin i ≤ u i ∧ u i < C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [Nat.cast_mul]
  constructor <;> nlinarith

theorem exists_copyBox {u : Site d} (hu : u ∈ C.assembledBox.cells) :
    ∃ t : Offset C.count, u ∈ (C.copyBox t).cells := by
  have hnonneg : ∀ i, 0 ≤ u i - C.origin i := by
    intro i
    exact sub_nonneg.mpr (hu i).1
  have hnat : ∀ i, (u i - C.origin i).toNat < (C.count i : ℕ) * (C.fringe i : ℕ) := by
    intro i
    apply (Int.toNat_lt (hnonneg i)).mpr
    have hi := (hu i).2
    change u i < C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) at hi
    rw [Nat.cast_mul] at hi ⊢
    nlinarith
  let t : Offset C.count := fun i =>
    ⟨(u i - C.origin i).toNat / (C.fringe i : ℕ),
      (Nat.div_lt_iff_lt_mul (C.fringe i).property).mpr (hnat i)⟩
  refine ⟨t, ?_⟩
  intro i
  have he := congrArg (fun n : ℕ => (n : ℤ))
    (Nat.mod_add_div (u i - C.origin i).toNat (C.fringe i : ℕ))
  simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hnonneg i)] at he
  have hrem0 : 0 ≤ (((u i - C.origin i).toNat % (C.fringe i : ℕ) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hrem : (((u i - C.origin i).toNat % (C.fringe i : ℕ) : ℕ) : ℤ) < (C.fringe i : ℤ) := by
    exact_mod_cast Nat.mod_lt (u i - C.origin i).toNat (C.fringe i).property
  change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ)
  rw [C.indexStep_eq_fringe t i]
  change C.origin i + (((u i - C.origin i).toNat / (C.fringe i : ℕ) : ℕ) : ℤ) *
      (C.fringe i : ℤ) ≤ u i ∧
    u i < C.origin i + (((u i - C.origin i).toNat / (C.fringe i : ℕ) : ℕ) : ℤ) *
      (C.fringe i : ℤ) + (C.fringe i : ℤ)
  constructor <;> nlinarith

theorem copyBox_unique {u : Site d} {t s : Offset C.count}
    (ht : u ∈ (C.copyBox t).cells) (hs : u ∈ (C.copyBox s).cells) : t = s := by
  funext i
  apply Fin.ext
  by_contra hne
  have ht' := ht i
  have hs' := hs i
  change C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((t i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at ht'
  change C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) ≤ u i ∧
    u i < C.origin i + ((s i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) at hs'
  rw [C.indexStep_eq_fringe t i] at ht'
  rw [C.indexStep_eq_fringe s i] at hs'
  have hw0 : 0 ≤ (C.fringe i : ℤ) := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : ((t i).val : ℤ) + 1 ≤ ((s i).val : ℤ) := by exact_mod_cast hlt
    have hm := mul_le_mul_of_nonneg_right hstep hw0
    nlinarith
  · have hstep : ((s i).val : ℤ) + 1 ≤ ((t i).val : ℤ) := by exact_mod_cast hgt
    have hm := mul_le_mul_of_nonneg_right hstep hw0
    nlinarith

/-- All copies in one aligned class form one literal contiguous rectangle. -/
theorem partition (u : Site d) : u ∈ C.assembledBox.cells ↔
    ∃! t : Offset C.count, u ∈ (C.copyBox t).cells := by
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := C.exists_copyBox hu
    exact ⟨t, ht, fun s hs => C.copyBox_unique hs ht⟩
  · rintro ⟨t, ht, _⟩
    exact C.copyBox_subset t ht

theorem cells_partition :
    Finset.univ.biUnion (fun t : Offset C.count => runGeometryCells (C.copyBox t)) =
      runGeometryCells C.assembledBox := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_runGeometryCells]
  exact ⟨fun ⟨t, ht⟩ => C.copyBox_subset t ht, C.exists_copyBox⟩







end AlignedAnchorClass



def anchorIntervalRank (cuts : Finset ℤ) (n : ℤ) : ℕ :=
  (cuts.filter (fun a => a ≤ n)).card

theorem anchorIntervalRank_le (cuts : Finset ℤ) (n : ℤ) :
    anchorIntervalRank cuts n ≤ cuts.card := Finset.card_filter_le _ _

theorem anchorIntervalRank_mono (cuts : Finset ℤ) : Monotone (anchorIntervalRank cuts) := by
  intro n m hnm
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, han⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, han.trans hnm⟩

def anchorIntervalProfile {d : ℕ} (cuts : Fin d → Finset ℤ) (u : Site d) :
    (i : Fin d) → Fin ((cuts i).card + 1) :=
  fun i => ⟨anchorIntervalRank (cuts i) (u i), Nat.lt_succ_of_le (anchorIntervalRank_le _ _)⟩











end ContinuousRectangleTilings


