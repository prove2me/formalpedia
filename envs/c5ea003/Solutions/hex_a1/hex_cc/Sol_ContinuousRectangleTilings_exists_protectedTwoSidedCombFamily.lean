-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:08:59.870754+00:00
-- url     : https://prove2.me/submissions/d865d781-e9e4-4cf2-a296-b8e816f132f1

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching

/-!
# Disjoint private wires in a three-dimensional grid

Keep endpoint columns in the plane `y = 0`. Each wire takes one step into
`y = 1` at its private connection height, where its horizontal segment
can pass over any foreign column label.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



















namespace PrivateWireSpec

























end PrivateWireSpec



















namespace PrivateWireSpec







end PrivateWireSpec















theorem wireGridBlock_cells_subset_stretched (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) {B : HalfOpenLatticeBox 3} {p : Site 3}
    (hp : p ∈ B.cells) : (wireGridBlock φ p).cells ⊆ (stretchedLatticeBox φ B).cells := by
  intro u hu i
  have hu' : φ i (p i) ≤ u i ∧ u i < φ i (p i + 1) := hu i
  have hl := (hmono i).monotone (hp i).1
  have hhi := (hp i).2
  have hh := (hmono i).monotone (show p i + 1 ≤ B.upper i by omega)
  exact ⟨hl.trans hu'.1, hu'.2.trans_le hh⟩















namespace PrivateWireSpec











end PrivateWireSpec



end ContinuousRectangleTilings

end

/-!
# Physical placement of a rectilinear network skeleton

A room occupies three quarters of a grid unit on each axis. Its core
is the middle quarter. Corridors join the matching transverse profile
through the literal gap between their endpoint rooms.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





namespace RectilinearNetworkSkeleton

variable {V E : Type} (K : RectilinearNetworkSkeleton V E)

































/-- A physical arena cell projects into the designated finite logical support.
The uniform dilation preserves any disjointness already proved there. -/
theorem placed_outer_subset_gridLift [Fintype V] [Fintype E]
    (T : ℕ) (hT : 0 < T) (U : Finset (Site 3))
    (hRoom : ∀ v, K.site v ∈ U)
    (hLink : ∀ e u, GridLinkSupport (K.site (K.left e)) (K.site (K.right e)) (K.axis e) u → u ∈ U) :
    (K.place T hT).arena ⊆ wireGridLiftCells (fun _ t => t * gridPitch T) U := by
  classical
  intro u hu
  let q : Site 3 := fun j => u j / gridPitch T
  have hq : q ∈ U := by
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hu
    cases c with
    | inl v =>
      have he : q = K.site v := roomBlock_index T hT _ u hc
      rw [he]
      exact hRoom v
    | inr e => exact hLink e q (K.gridLink_index T hT e u hc)
  apply Finset.mem_biUnion.mpr
  refine ⟨q, hq, ((wireGridBlock _ q).mem_finsetCells_iff u).mpr ?_⟩
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  intro j
  change q j * gridPitch T ≤ u j ∧ u j < (q j + 1) * gridPitch T
  refine ⟨(Int.le_ediv_iff_mul_le hp).mp (le_refl _), ?_⟩
  apply lt_of_not_ge
  intro h
  have hc : q j + 1 ≤ q j := (Int.le_ediv_iff_mul_le hp).mpr h
  omega

end RectilinearNetworkSkeleton

end ContinuousRectangleTilings

end

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray





theorem mem_blockedCohortMeshLabels_of_interval {ι : Type*} {S : Finset ι}
    {B : ι → HalfOpenLatticeBox 3} {T : ℕ} {axis : Fin 3} {t : ι} (ht : t ∈ S)
    {x : ℤ} (hx : (B t).lower axis ≤ x ∧ x < (B t).upper axis) :
    x / gridPitch T ∈ blockedCohortMeshLabels S B T axis :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨x, Finset.mem_Ico.mpr hx, rfl⟩⟩





namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Finite supports and actual separation for the two-sided cohort combs. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open PrivateCohortComb RectilinearNetworkSkeleton

variable {n : ℕ} (W : TwoSidedCohortComb n)





private theorem wireSite_eq_of_coords {x y z : ℤ} {u : Site 3}
    (hx : u 0 = x) (hy : u 1 = y) (hz : u 2 = z) : wireSite x y z = u := by
  funext j
  fin_cases j
  · exact hx.symm
  · exact hy.symm
  · exact hz.symm

theorem mem_gridCells (u : Site 3) :
    u ∈ W.gridCells ↔
      (∃ j, u 0 = W.label j ∧
        ((u 1 = W.lane j ∧ min (W.height j) W.level ≤ u 2 ∧ u 2 ≤ max (W.height j) W.level) ∨
          (min (W.lane j) W.spineY ≤ u 1 ∧ u 1 ≤ max (W.lane j) W.spineY ∧ u 2 = W.level))) ∨
      (u 1 = W.spineY ∧ u 2 = W.level ∧ W.label 0 ≤ u 0 ∧ u 0 ≤ W.label (Fin.last n)) := by
  simp only [gridCells, branchGridCells, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (⟨j, ⟨t, ⟨hl, hh⟩, rfl⟩ | ⟨t, ⟨hl, hh⟩, rfl⟩⟩ | ⟨t, ⟨hl, hh⟩, rfl⟩)
    · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, hl, hh⟩⟩
    · exact Or.inl ⟨j, rfl, Or.inr ⟨hl, hh, rfl⟩⟩
    · exact Or.inr ⟨rfl, rfl, hl, hh⟩
  · rintro (⟨j, hx, ⟨hy, hl, hh⟩ | ⟨hl, hh, hz⟩⟩ | ⟨hy, hz, hl, hh⟩)
    · exact Or.inl ⟨j, Or.inl ⟨u 2, ⟨hl, hh⟩, wireSite_eq_of_coords hx hy rfl⟩⟩
    · exact Or.inl ⟨j, Or.inr ⟨u 1, ⟨hl, hh⟩, wireSite_eq_of_coords hx rfl hz⟩⟩
    · exact Or.inr ⟨u 0, ⟨hl, hh⟩, wireSite_eq_of_coords rfl hy hz⟩

private theorem labels_range (j : Fin (n + 1)) :
    W.label 0 ≤ W.label j ∧ W.label j ≤ W.label (Fin.last n) :=
  ⟨W.labels_ordered.monotone (Fin.zero_le j), W.labels_ordered.monotone (Fin.le_last j)⟩

theorem roomSite_mem_gridCells (v : Room n) : W.roomSite v ∈ W.gridCells := by
  apply (W.mem_gridCells _).mpr
  rcases v with j | j | j
  · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, min_le_left _ _, le_max_left _ _⟩⟩
  · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, min_le_right _ _, le_max_right _ _⟩⟩
  · exact Or.inr ⟨rfl, rfl, W.labels_range j⟩

theorem linkSupport_subset_gridCells (e : Link n) (u : Site 3)
    (h : W.linkSupport e u) : u ∈ W.gridCells := by
  apply (W.mem_gridCells _).mpr
  rcases e with j | j | j
  · obtain ⟨hx, hy, hl, hh⟩ := (W.terminalSupport_iff j u).mp h
    exact Or.inl ⟨j, hx, Or.inl ⟨hy, hl, hh.le⟩⟩
  · obtain ⟨hx, hl, hh, hz⟩ := (W.elbowSupport_iff j u).mp h
    exact Or.inl ⟨j, hx, Or.inr ⟨hl, hh.le, hz⟩⟩
  · obtain ⟨hl, hh, hy, hz⟩ := (W.spineSupport_iff j u).mp h
    exact Or.inr ⟨hy, hz, (W.labels_range j.castSucc).1.trans hl, hh.le.trans (W.labels_range j.succ).2⟩

theorem physical_arena_subset (T : ℕ) (hT : 0 < T) :
    (W.physical T hT).arena ⊆ wireGridLiftCells (fun _ t => t * gridPitch T) W.gridCells :=
  W.skeleton.placed_outer_subset_gridLift T hT W.gridCells W.roomSite_mem_gridCells
    W.linkSupport_subset_gridCells



theorem gridCells_disjoint {m : ℕ} {Z : TwoSidedCohortComb m}
    (hLabel : Disjoint W.labels Z.labels) (hLevel : W.level ≠ Z.level) (hSpine : W.spineY = Z.spineY) :
    Disjoint W.gridCells Z.gridCells := by
  apply Finset.disjoint_left.mpr
  intro u hW hZ
  rcases (W.mem_gridCells u).mp hW with ⟨j, hx, hu⟩ | ⟨hy, hz, _⟩ <;>
    rcases (Z.mem_gridCells u).mp hZ with ⟨k, hx', hu'⟩ | ⟨hy', hz', _⟩
  · exact Finset.disjoint_left.mp hLabel
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hx.symm⟩)
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hx'.symm⟩)
  · have hLane := W.off_spine j
    rcases hu with h | h <;> omega
  · have hLane := Z.off_spine k
    rcases hu' with h | h <;> omega
  · exact hLevel (hz.symm.trans hz')

theorem physical_arena_disjoint {m : ℕ} {Z : TwoSidedCohortComb m}
    (hLabel : Disjoint W.labels Z.labels) (hLevel : W.level ≠ Z.level) (hSpine : W.spineY = Z.spineY)
    (T : ℕ) (hT : 0 < T) :
    Disjoint (W.physical T hT).arena (Z.physical T hT).arena := by
  have hP : 0 < gridPitch T := by unfold gridPitch; positivity
  exact (wireGridLiftCells_disjoint (fun _ t => t * gridPitch T)
    (fun _ _ _ h => mul_lt_mul_of_pos_right h hP) (W.gridCells_disjoint hLabel hLevel hSpine)).mono
    (W.physical_arena_subset T hT) (Z.physical_arena_subset T hT)



end ContinuousRectangleTilings.TwoSidedCohortComb

end

/-! Exact avoidance of the three regular comb segment types. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Finite exclusions leave actual distinct usable deck levels in a
bounded literal half-open interval. The exclusion count is additive. -/
theorem exists_privateGridLevels_avoiding {ι : Type*} (cohorts : Finset ι) (used : Finset ℤ)
    (lo hi : ℤ) (hRoom : lo + (cohorts.card : ℤ) + (used.card : ℤ) ≤ hi) :
    ∃ level : ι → ℤ, (cohorts : Set ι).InjOn level ∧
      ∀ t ∈ cohorts, lo ≤ level t ∧ level t < hi ∧ level t ∉ used := by
  classical
  let pool := Finset.Ico lo hi \ used
  have hCard : cohorts.card ≤ pool.card := by
    have hUnion : (Finset.Ico lo hi).card ≤ pool.card + used.card := by
      have hSub : Finset.Ico lo hi ⊆ pool ∪ used := by
        intro x hx
        by_cases hm : x ∈ used
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
      exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [Int.card_Ico] at hUnion
    omega
  obtain ⟨choice, hChoice, hSize⟩ := Finset.exists_subset_card_eq hCard
  let e : ↥cohorts ≃ ↥choice := Fintype.equivOfCardEq (by simp [hSize])
  let level (t : ι) : ℤ := if ht : t ∈ cohorts then (e ⟨t, ht⟩).val else lo
  refine ⟨level, ?_, ?_⟩
  · intro t ht s hs hEq
    have ht' : t ∈ cohorts := ht
    have hs' : s ∈ cohorts := hs
    dsimp only [level] at hEq
    rw [dif_pos ht', dif_pos hs'] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  · intro t ht
    have h := Finset.mem_sdiff.mp (hChoice (e ⟨t, ht⟩).property)
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp h.1
    simpa [level, ht] using And.intro hl (And.intro hu h.2)



end ContinuousRectangleTilings

end

/-! Simultaneous two-sided cohort combs with finite shelf exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_twoSidedCohortComb_of_terminalSites {ι : Type*} (J : Finset ι) (n : ℕ)
    (hCard : J.card = n + 1) (p : ι → Site 3)
    (hx : (J : Set ι).InjOn (fun t => p t 0)) (level spineY : ℤ)
    (hLevel : ∀ t ∈ J, p t 2 ≠ level) (hSpine : ∀ t ∈ J, p t 1 ≠ spineY) :
    ∃ (W : TwoSidedCohortComb n) (order : Fin (n + 1) ≃ ↥J),
      W.level = level ∧ W.spineY = spineY ∧
      ∀ j, W.roomSite (PrivateCohortComb.terminal j) = p (order j).val := by
  classical
  let S := J.image (fun t => p t 0)
  have hS : S.card = n + 1 := (Finset.card_image_of_injOn hx).trans hCard
  let sorted := S.orderIsoOfFin hS
  let labelOf (t : ↥J) : ↥S :=
    ⟨p t.val 0, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
  have bijective : Function.Bijective labelOf := by
    constructor
    · intro a b h
      exact Subtype.ext (hx a.property b.property (congrArg Subtype.val h))
    · intro x
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  let labelEquiv := Equiv.ofBijective labelOf bijective
  let order := sorted.toEquiv.trans labelEquiv.symm
  let W : TwoSidedCohortComb n := {
    label := fun j => (sorted j).val
    height := fun j => p (order j).val 2
    lane := fun j => p (order j).val 1
    level := level
    spineY := spineY
    labels_ordered := fun _ _ h => sorted.strictMono h
    off_level := fun j => hLevel _ (order j).property
    off_spine := fun j => hSpine _ (order j).property }
  refine ⟨W, order, rfl, rfl, ?_⟩
  intro j
  have hLabel : p (order j).val 0 = (sorted j).val :=
    congrArg Subtype.val (labelEquiv.apply_symm_apply (sorted j))
  funext i
  fin_cases i
  · exact hLabel.symm
  · rfl
  · rfl

namespace TwoSidedCohortComb

open PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)

/-- The whole path, including arbitrary terminal lanes and long
spine segments, lies in the literal grid enclosure. -/
theorem gridCells_subset_enclosure (B : HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1) :
    (W.gridCells : Set (Site 3)) ⊆ B.cells := by
  intro u hu
  rcases (W.mem_gridCells u).mp hu with ⟨j, hx, h | h⟩ | ⟨hy, hz, hlo, hhi⟩
  · have h0 : B.lower 0 ≤ W.label j ∧ W.label j < B.upper 0 := hTerminal j 0
    have h1 : B.lower 1 ≤ W.lane j ∧ W.lane j < B.upper 1 := hTerminal j 1
    have h2 : B.lower 2 ≤ W.height j ∧ W.height j < B.upper 2 := hTerminal j 2
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      rw [hx]
      exact h0
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      rw [h.1]
      exact h1
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      omega
  · have h0 : B.lower 0 ≤ W.label j ∧ W.label j < B.upper 0 := hTerminal j 0
    have h1 : B.lower 1 ≤ W.lane j ∧ W.lane j < B.upper 1 := hTerminal j 1
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      rw [hx]
      exact h0
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      omega
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      rw [h.2.2]
      exact hLevel
  · have h0 : B.lower 0 ≤ W.label 0 := (hTerminal 0 0).1
    have hN : W.label (Fin.last n) < B.upper 0 := (hTerminal (Fin.last n) 0).2
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      omega
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      rw [hy]
      exact hSpine
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      rw [hz]
      exact hLevel

theorem physical_arena_subset_enclosure (T : ℕ) (hT : 0 < T) (B : HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1) :
    (W.physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ x => x * RectilinearNetworkSkeleton.gridPitch T) B).finsetCells := by
  intro u hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hu)
  have hTp : (0 : ℤ) < T := by exact_mod_cast hT
  have hP : 0 < RectilinearNetworkSkeleton.gridPitch T := by
    dsimp only [RectilinearNetworkSkeleton.gridPitch]; omega
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mpr
  apply wireGridBlock_cells_subset_stretched _ (fun _ _ _ h => mul_lt_mul_of_pos_right h hP)
    (W.gridCells_subset_enclosure B hTerminal hLevel hSpine hv)
  exact (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hu

/-- A literal whole regular comb avoids every registered obstacle
when its three segment types use the listed free transverse labels. -/
theorem physical_avoids_split_obstacles (T : ℕ) (hT : 0 < T)
    {ι : Type*} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hRiser : ∀ i ∈ I, ∀ j,
      W.label j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 0 ∨
        W.lane j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 1)
    (hElbow : ∀ i ∈ I, ∀ j,
      W.label j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 0 ∨
        W.level ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 2)
    (hSpine : ∀ i ∈ I,
      W.spineY ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 1 ∨
        W.level ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 2) :
    Disjoint (W.physical T hT).arena (I.biUnion fun i => (R i).finsetCells) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hR
  obtain ⟨i, hi, hxR⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hx)
  have hPitch : 0 < gridPitch T := by
    have ht := Int.natCast_pos.mpr hT
    unfold gridPitch
    omega
  have hGrid (j : Fin 3) : x j / gridPitch T = p j := by
    have h := ((wireGridBlock (fun _ x => x * gridPitch T) p).mem_finsetCells_iff x).mp hp' j
    change p j * gridPitch T ≤ x j ∧ x j < (p j + 1) * gridPitch T at h
    have hL := (Int.le_ediv_iff_mul_le hPitch).mpr h.1
    have hU := (Int.ediv_lt_iff_lt_mul hPitch).mpr h.2
    omega
  have hHit (j : Fin 3) : p j ∈ blockedCohortMeshLabels ({i} : Finset ι) R T j :=
    (hGrid j) ▸ mem_blockedCohortMeshLabels_of_interval (Finset.mem_singleton_self i)
      (((R i).mem_finsetCells_iff x).mp hxR j)
  rcases (W.mem_gridCells p).mp hp with ⟨j, hx', hp'' | hp''⟩ | ⟨hy', hz', _, _⟩
  · exact (hRiser i hi j).elim (fun h => h (hx' ▸ hHit 0)) (fun h => h (hp''.1 ▸ hHit 1))
  · exact (hElbow i hi j).elim (fun h => h (hx' ▸ hHit 0)) (fun h => h (hp''.2.2 ▸ hHit 2))
  · exact (hSpine i hi).elim (fun h => h (hy' ▸ hHit 1)) (fun h => h (hz' ▸ hHit 2))

end TwoSidedCohortComb

/-- Route all cohorts through genuine private deck levels and one
common spine lane while retaining each actual terminal site. The three
blocker conditions apply to the whole physical riser, elbow, and spine. -/
theorem exists_protectedTwoSidedCombFamily_p2mProof_3d2855e70c86 {κ ι ρ : Type} [Fintype κ]
    (n : κ → ℕ) (members : κ → Finset ι) (site : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → site t ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => site i 0))
    (obstacles : Finset ρ) (R : ρ → HalfOpenLatticeBox 3)
    (deckBan spineBan : Finset ℤ) (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + (deckBan.card : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + (spineBan.card : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hTerminalDeck : ∀ c t, t ∈ members c → site t 2 ∈ deckBan)
    (hTerminalSpine : ∀ c t, t ∈ members c → site t 1 ∈ spineBan)
    (hRiser : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1)
    (hElbow : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan)
    (hSpine : ∀ o ∈ obstacles,
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ spineBan ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan) :
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, (W c).level ∈ Finset.Ico deckLo deckHi ∧ (W c).level ∉ deckBan ∧
        (W c).spineY ∈ Finset.Ico spineLo spineHi ∧ (W c).spineY ∉ spineBan) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  classical
  obtain ⟨level, hInj, hUsable⟩ := exists_privateGridLevels_avoiding (Finset.univ : Finset κ) deckBan
    deckLo deckHi (by simpa only [Finset.card_univ] using hDeckRoom)
  obtain ⟨s, _, hS⟩ := exists_privateGridLevels_avoiding (Finset.univ : Finset Unit) spineBan
    spineLo spineHi (by simpa using hSpineRoom)
  let spine := s ()
  have hLv (c : κ) := hUsable c (Finset.mem_univ _)
  have hSp := hS () (Finset.mem_univ _)
  choose W order hLevel hCommon hSite using fun c =>
    exists_twoSidedCohortComb_of_terminalSites (members c) (n c) (hMembers c) site
      hX.injOn (level c) spine
      (fun t ht h => (hLv c).2.2 (h ▸ hTerminalDeck c t ht))
      (fun t ht h => hSp.2.2 (show spine ∈ spineBan from h ▸ hTerminalSpine c t ht))
  have hx (c : κ) (j : Fin (n c + 1)) : (W c).label j = site (order c j).val 0 :=
    congrFun (hSite c j) 0
  have hy (c : κ) (j : Fin (n c + 1)) : (W c).lane j = site (order c j).val 1 :=
    congrFun (hSite c j) 1
  refine ⟨W, order, hSite, ?_, ?_, ?_, ?_⟩
  · intro c
    apply (W c).physical_arena_subset_enclosure T hT grid
    · intro j
      rw [hSite c j]
      exact hSites c _ (order c j).property
    · rw [hLevel c]
      exact ⟨hDeckGrid.1.trans (hLv c).1, (hLv c).2.1.trans_le hDeckGrid.2⟩
    · rw [hCommon c]
      exact ⟨hSpineGrid.1.trans hSp.1, hSp.2.1.trans_le hSpineGrid.2⟩
  · intro c d hne
    apply (W c).physical_arena_disjoint (Z := W d) _ _ ((hCommon c).trans (hCommon d).symm) T hT
    · apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨j, _, hJ⟩ := Finset.mem_image.mp hz
      obtain ⟨k, _, hK⟩ := Finset.mem_image.mp hw
      have he : (order c j).val = (order d k).val := hX ((hx c j).symm.trans (hJ.trans (hK.symm.trans (hx d k))))
      exact Finset.disjoint_left.mp (hSeparate hne) (order c j).property (he.symm ▸ (order d k).property)
    · rw [hLevel c, hLevel d]
      exact fun h => hne (hInj (Finset.mem_univ _) (Finset.mem_univ _) h)
  · intro c
    rw [hLevel c, hCommon c]
    exact ⟨Finset.mem_Ico.mpr ⟨(hLv c).1, (hLv c).2.1⟩, (hLv c).2.2,
      Finset.mem_Ico.mpr ⟨hSp.1, hSp.2.1⟩, hSp.2.2⟩
  · intro c
    apply (W c).physical_avoids_split_obstacles T hT obstacles R
    · intro o ho j
      rw [hx c j, hy c j]
      exact hRiser o ho c _ (order c j).property
    · intro o ho j
      rw [hx c j, hLevel c]
      exact (hElbow o ho c _ (order c j).property).imp id
        (fun h hm => (hLv c).2.2 (h hm))
    · intro o ho
      rw [hCommon c, hLevel c]
      exact (hSpine o ho).imp (fun h hm => hSp.2.2 (h hm))
        (fun h hm => (hLv c).2.2 (h hm))

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily_p2mProof_3d2855e70c86 := @ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily_p2mProof_3d2855e70c86
