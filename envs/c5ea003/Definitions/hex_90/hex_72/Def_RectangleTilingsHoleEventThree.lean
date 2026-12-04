-- Prove2me | Definitions.hex_90.hex_72.Def_RectangleTilingsHoleEventThree
-- name    : RectangleTilingsHoleEventThree
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:46.168407+00:00
-- url     : https://prove2.me/theorems/9072b4ad-d80f-5cc0-8b9f-be82519e24f2
-- title:
--   RectangleTilingsHoleEventThree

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
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Absorbing a bounded hole into literal output tails

Within a periodic two-dimensional work carrier, fill the portion below
the event. Reserve two families of tails, starting at the event's lower
and upper endpoints on the complementary pieces of the footprint.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The output tails occupy the literal intervals starting at the two
event endpoints. -/
noncomputable def holeEventTails (base footprint : Finset (Site 2)) (start : ℤ)
    (front height rear : ℕ) : Finset (Site 3) :=
  tailPrismCells (start + (front : ℤ)) (height + rear) (base \ footprint) ∪
    tailPrismCells (start + ((front + height : ℕ) : ℤ)) rear footprint

/-- The work carrier is the disjoint union of its lower stage, the
physical hole and the two output tails. -/
theorem holeEvent_partition (base footprint : Finset (Site 2)) (hfoot : footprint ⊆ base)
    (start : ℤ) (front height rear : ℕ) :
    let lower := tailPrismCells start front base
    let hole := tailPrismCells (start + (front : ℤ)) height footprint
    let tails := holeEventTails base footprint start front height rear
    Disjoint lower hole ∧ Disjoint (lower ∪ hole) tails ∧
      (lower ∪ hole) ∪ tails = tailPrismCells start (front + height + rear) base := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hL hH
    have h₁ := (mem_tailPrismCells _ _ _ u).mp hL
    have h₂ := (mem_tailPrismCells _ _ _ u).mp hH
    omega
  · apply Finset.disjoint_left.mpr
    intro u hpre ht
    have hp := Finset.mem_union.mp hpre
    have ht' := Finset.mem_union.mp ht
    rcases hp with hp | hp
    · have hL := (mem_tailPrismCells _ _ _ u).mp hp
      rcases ht' with h | h
      · have hx := (mem_tailPrismCells _ _ _ u).mp h
        omega
      · have hx := (mem_tailPrismCells _ _ _ u).mp h
        push_cast at hx
        omega
    · have hH := (mem_tailPrismCells _ _ _ u).mp hp
      rcases ht' with h | h
      · have hx := (mem_tailPrismCells _ _ _ u).mp h
        exact (Finset.mem_sdiff.mp hx.2.2).2 hH.2.2
      · have hx := (mem_tailPrismCells _ _ _ u).mp h
        push_cast at hx
        omega
  · ext u
    simp only [holeEventTails, Finset.mem_union, mem_tailPrismCells, Finset.mem_sdiff,
      Nat.cast_add]
    constructor
    · rintro ((⟨hlo, hhi, hb⟩ | ⟨hlo, hhi, hf⟩) |
        (⟨hlo, hhi, hb, _⟩ | ⟨hlo, hhi, hf⟩))
      · exact ⟨hlo, by omega, hb⟩
      · exact ⟨by omega, by omega, hfoot hf⟩
      · exact ⟨by omega, by omega, hb⟩
      · exact ⟨by omega, by omega, hfoot hf⟩
    · rintro ⟨hl, hh, hb⟩
      by_cases hf : u 0 < start + (front : ℤ)
      · exact Or.inl (Or.inl ⟨hl, hf, hb⟩)
      · by_cases hfoot' : (fun j => u j.succ) ∈ footprint
        · by_cases he : u 0 < start + (front : ℤ) + (height : ℤ)
          · exact Or.inl (Or.inr ⟨by omega, he, hfoot'⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega, hfoot'⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega, hb, hfoot'⟩)

/-- A periodic work carrier supplies a positive below-event filling.
Its emitted prefix charge is exactly the physical hole charge, while its
actual tail region carries the opposite charge. -/
theorem TwoAxisCondition.exists_holeEvent_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (B : HalfOpenLatticeBox 2) (F : Finset (Site 2)),
      F ⊆ B.finsetCells →
      (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      (∃ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      ∀ (start : ℤ) (front height rear : ℕ),
        (front = 0 ∨ cutoff ≤ front) → cutoff ≤ front + height + rear →
        let lower := tailPrismCells start front B.finsetCells
        let hole := tailPrismCells (start + (front : ℤ)) height F
        let tails := holeEventTails B.finsetCells F start front height rear
        FiniteRegionTiling P lower ∧
        finiteRegionCharge P (lower ∪ hole) = finiteRegionCharge P hole ∧
        finiteRegionCharge P tails = -finiteRegionCharge P hole := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨cutoff, fun B F hF hsize ⟨j, hj⟩ start front height rear hfront htotal => ?_⟩
  have hstage (n : ℕ) (hn : cutoff ≤ n) :
      FiniteRegionTiling P (tailPrismCells start n B.finsetCells) := by
    rw [tailPrismCells_box]
    apply hfill
    · intro k
      refine Fin.cases ?_ (fun v => ?_) k
      · simpa [tailPrismBox] using (Int.ofNat_le.mpr hn)
      · simpa [tailPrismBox] using hsize v
    · exact ⟨j.succ, by simpa [tailPrismBox] using hj⟩
  let lower := tailPrismCells start front B.finsetCells
  let hole := tailPrismCells (start + (front : ℤ)) height F
  let tails := holeEventTails B.finsetCells F start front height rear
  have hLOW : FiniteRegionTiling P lower := by
    rcases hfront with he | hf
    · have h0 : lower = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hb := (mem_tailPrismCells start front B.finsetCells u).mp hu
        omega
      rw [h0]
      exact FiniteRegionTiling.empty P
    · exact hstage front hf
  obtain ⟨hLH, hPT, hc⟩ := holeEvent_partition B.finsetCells F hF start front height rear
  have hprefix : finiteRegionCharge P (lower ∪ hole) = finiteRegionCharge P hole := by
    rw [finiteRegionCharge_union P lower hole hLH, hLOW.charge_eq_zero, zero_add]
  have hsum := finiteRegionCharge_union P (lower ∪ hole) tails hPT
  change (lower ∪ hole) ∪ tails = _ at hc
  rw [hc, (hstage _ htotal).charge_eq_zero, hprefix] at hsum
  exact ⟨hLOW, hprefix, eq_neg_of_add_eq_zero_right hsum.symm⟩

end ContinuousRectangleTilings


