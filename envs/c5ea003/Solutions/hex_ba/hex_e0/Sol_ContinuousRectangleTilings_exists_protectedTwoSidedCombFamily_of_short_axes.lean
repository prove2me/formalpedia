-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily_of_short_axes
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:12:08.993483+00:00
-- url     : https://prove2.me/submissions/29c0dc45-4108-451d-a715-a24570acda23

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_a1.hex_cc.Thm_ContinuousRectangleTilings_exists_protectedTwoSidedCombFamily

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray



theorem blockedCohortMeshLabels_card_le {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T width : ℕ) (axis : Fin 3) (hWidth : ∀ t ∈ S, (B t).upper axis - (B t).lower axis ≤ (width : ℤ)) :
    (blockedCohortMeshLabels S B T axis).card ≤ S.card * width := by
  calc
    _ ≤ ∑ t ∈ S, ((Finset.Ico ((B t).lower axis) ((B t).upper axis)).image (· / gridPitch T)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ S, width := by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans ?_
      rw [Int.card_Ico]
      exact Int.toNat_le.mpr (hWidth t ht)
    _ = _ := by simp







namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Select disjoint two-sided combs around long stationary obstacles and actual native leads. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Each obstacle may be arbitrarily long in its declared axis. The
deck only tests short z widths, and the spine only tests the short y
widths of z-long obstacles. The terminals retain their exact labels. -/
theorem exists_protectedTwoSidedCombFamily_of_short_axes_p2mProof_3961584667af
    {κ ι ρ : Type} [Fintype κ] [Fintype ι]
    (n : κ → ℕ) (members : κ → Finset ι) (site : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → site t ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => site i 0))
    (obstacles : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (width : ℕ)
    (hShort : ∀ o ∈ obstacles, ∀ j ≠ long o, (R o).upper j - (R o).lower j ≤ (width : ℤ))
    (extraDeck : Finset ℤ)
    (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + ((obstacles.card * width : ℕ) : ℤ) + extraDeck.card + (Fintype.card ι : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) + (Fintype.card ι : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hPrivateX : ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) R T 0)
    (hPrivateY : ∀ c t, t ∈ members c →
      site t 1 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) R T 1) :
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, (W c).level ∉ extraDeck) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  classical
  let deck := obstacles.filter fun o => long o ≠ 2
  let spine := obstacles.filter fun o => long o = 2
  let termDeck := (Finset.univ : Finset ι).image fun t => site t 2
  let termSpine := (Finset.univ : Finset ι).image fun t => site t 1
  let badDeck := blockedCohortMeshLabels deck R T 2
  let badSpine := blockedCohortMeshLabels spine R T 1
  have hDeck : badDeck.card ≤ obstacles.card * width := by
    refine (blockedCohortMeshLabels_card_le deck R T width 2 ?_).trans ?_
    · intro o ho
      obtain ⟨ho, hp⟩ := Finset.mem_filter.mp ho
      exact hShort o ho 2 (Ne.symm hp)
    · exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hSp : badSpine.card ≤ obstacles.card * width := by
    refine (blockedCohortMeshLabels_card_le spine R T width 1 ?_).trans ?_
    · intro o ho
      obtain ⟨ho, hp⟩ := Finset.mem_filter.mp ho
      exact hShort o ho 1 (by rw [hp]; decide)
    · exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hSmall (S : Finset ρ) (o : ρ) (ho : o ∈ S) (j : Fin 3) :
      blockedCohortMeshLabels ({o} : Finset ρ) R T j ⊆ blockedCohortMeshLabels S R T j := by
    intro x hx
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hx
    have hEq := Finset.mem_singleton.mp hp
    exact Finset.mem_biUnion.mpr ⟨p, hEq.symm ▸ ho, h⟩
  have hRiser (o : ρ) (ho : o ∈ obstacles) (c : κ) (t : ι) (ht : t ∈ members c) :
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
      site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1 := by
    by_cases hx : long o = 0
    · exact Or.inr fun h => hPrivateY c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 1 h)
    · exact Or.inl fun h => hPrivateX c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 0 h)
  have hElbow (o : ρ) (ho : o ∈ obstacles) (c : κ) (t : ι) (ht : t ∈ members c) :
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
      blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ badDeck ∪ extraDeck ∪ termDeck := by
    by_cases hx : long o = 0
    · exact Or.inr (((hSmall deck o (Finset.mem_filter.mpr ⟨ho, by rw [hx]; decide⟩) 2).trans Finset.subset_union_left).trans Finset.subset_union_left)
    · exact Or.inl fun h => hPrivateX c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 0 h)
  have hSpine (o : ρ) (ho : o ∈ obstacles) :
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ badSpine ∪ termSpine ∨
      blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ badDeck ∪ extraDeck ∪ termDeck := by
    by_cases hz : long o = 2
    · exact Or.inl ((hSmall spine o (Finset.mem_filter.mpr ⟨ho, hz⟩) 1).trans Finset.subset_union_left)
    · exact Or.inr (((hSmall deck o (Finset.mem_filter.mpr ⟨ho, hz⟩) 2).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have hTermDeck : termDeck.card ≤ Fintype.card ι := by
    simpa only [termDeck, Finset.card_univ] using
      Finset.card_image_le (f := fun t => site t 2) (s := (Finset.univ : Finset ι))
  have hTermSpine : termSpine.card ≤ Fintype.card ι := by
    simpa only [termSpine, Finset.card_univ] using
      Finset.card_image_le (f := fun t => site t 1) (s := (Finset.univ : Finset ι))
  have hDeckCount : (badDeck ∪ extraDeck ∪ termDeck).card ≤
      obstacles.card * width + extraDeck.card + Fintype.card ι :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hDeck _)) hTermDeck)
  have hSpineCount : (badSpine ∪ termSpine).card ≤ obstacles.card * width + Fintype.card ι :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hSp hTermSpine)
  obtain ⟨W, order, hSite, hInside, hDisj, hLevels, hAvoid⟩ := exists_protectedTwoSidedCombFamily
    n members site T hT grid hMembers hSites hSeparate hX obstacles R
    (badDeck ∪ extraDeck ∪ termDeck) (badSpine ∪ termSpine) deckLo deckHi spineLo spineHi
    (by have h := Int.ofNat_le.mpr hDeckCount; omega) (by have h := Int.ofNat_le.mpr hSpineCount; omega)
    hDeckGrid hSpineGrid
    (fun _ t _ => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    (fun _ t _ => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    hRiser hElbow hSpine
  exact ⟨W, order, hSite, hInside, hDisj, fun c h =>
    (hLevels c).2.1 (Finset.mem_union_left _ (Finset.mem_union_right _ h)), hAvoid⟩




end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily_of_short_axes_p2mProof_3961584667af := @ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily_of_short_axes_p2mProof_3961584667af
