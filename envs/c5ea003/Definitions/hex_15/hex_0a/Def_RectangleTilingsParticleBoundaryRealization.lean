-- Prove2me | Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
-- name    : RectangleTilingsParticleBoundaryRealization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:20:46.140883+00:00
-- url     : https://prove2.me/theorems/150a45d9-2e87-5366-9ad6-2df2b3848ee1
-- title:
--   RectangleTilingsParticleBoundaryRealization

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
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Actual stage reserves for stable and active particles

The context of a primitive replacement reserves complete stationary
columns. The active inventories reserve their literal input prefixes
and output tails. This matches the boundaries used for stage joins.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open SparseDetours

def Boundary.footprints {a : ℕ} (S : Boundary a) : Finset (Site 2) :=
  S.anchors.biUnion fun p => (square a p).finsetCells

def Boundary.append {a : ℕ} (S T : Boundary a)
    (hcross : Disjoint S.footprints T.footprints) : Boundary a where
  anchors := S.anchors ∪ T.anchors
  height p := if p ∈ S.anchors then S.height p else T.height p
  disjoint := by
    intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact S.disjoint hp hq hne
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp hcross
        (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩) (Finset.mem_biUnion.mpr ⟨q, hq, hv⟩)
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp hcross
        (Finset.mem_biUnion.mpr ⟨q, hq, hv⟩) (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩)
    · exact T.disjoint hp hq hne

theorem Boundary.footprints_append {a : ℕ} (S T : Boundary a)
    (hcross : Disjoint S.footprints T.footprints) :
    (S.append T hcross).footprints = S.footprints ∪ T.footprints := by
  ext u
  simp only [Boundary.footprints, Boundary.append, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, hu⟩
    · exact Or.inl ⟨p, hp, hu⟩
    · exact Or.inr ⟨p, hp, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, Or.inl hp, hu⟩
    · exact ⟨p, Or.inr hp, hu⟩

theorem Boundary.anchor_disjoint {a : ℕ} (S T : Boundary a) (ha : 0 < a)
    (hcross : Disjoint S.footprints T.footprints) : Disjoint S.anchors T.anchors := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hpos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hmem : p ∈ (square a p).finsetCells := by
    apply ((square a p).mem_finsetCells_iff p).mpr
    intro i
    exact ⟨le_rfl, lt_add_of_pos_right _ hpos⟩
  exact Finset.disjoint_left.mp hcross (Finset.mem_biUnion.mpr ⟨p, hp, hmem⟩)
    (Finset.mem_biUnion.mpr ⟨p, hq, hmem⟩)

private theorem Boundary.append_biUnion {a d : ℕ} (S T : Boundary a) (ha : 0 < a)
    (hcross : Disjoint S.footprints T.footprints) (f : Site 2 → ℕ → Finset (Site d)) :
    (S.append T hcross).anchors.biUnion (fun p => f p ((S.append T hcross).height p)) =
      S.anchors.biUnion (fun p => f p (S.height p)) ∪ T.anchors.biUnion (fun p => f p (T.height p)) := by
  have hdis := S.anchor_disjoint T ha hcross
  ext u
  simp only [Boundary.append, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, hu⟩
    · exact Or.inl ⟨p, hp, by simpa only [if_pos hp] using hu⟩
    · have hnot : p ∉ S.anchors := fun h => Finset.disjoint_left.mp hdis h hp
      exact Or.inr ⟨p, hp, by simpa only [if_neg hnot] using hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, Or.inl hp, by simpa only [if_pos hp] using hu⟩
    · have hnot : p ∉ S.anchors := fun h => Finset.disjoint_left.mp hdis h hp
      exact ⟨p, Or.inr hp, by simpa only [if_neg hnot] using hu⟩

theorem Boundary.prefix_append {a : ℕ} (S T : Boundary a) (ha : 0 < a)
    (hcross : Disjoint S.footprints T.footprints) (start : ℤ) :
    (S.append T hcross).prefix start = S.prefix start ∪ T.prefix start :=
  S.append_biUnion T ha hcross (fun p height => tailPrismCells start height (square a p).finsetCells)

theorem Boundary.tail_append {a : ℕ} (S T : Boundary a) (ha : 0 < a)
    (hcross : Disjoint S.footprints T.footprints) (start : ℤ) (H : ℕ) :
    (S.append T hcross).tail start H = S.tail start H ∪ T.tail start H :=
  S.append_biUnion T ha hcross (fun p height =>
    tailPrismCells (start + (height : ℤ)) (H - height) (square a p).finsetCells)

theorem Boundary.reserves_of_stationary {a : ℕ} (S : Boundary a) (start : ℤ) (H : ℕ)
    (hH : ∀ p ∈ S.anchors, S.height p ≤ H) :
    S.prefix start ∪ S.tail start H = tailPrismCells start H S.footprints := by
  ext u
  simp only [Boundary.prefix, Boundary.tail, Boundary.footprints, Finset.mem_union,
    Finset.mem_biUnion, mem_tailPrismCells]
  have hcast (p : Site 2) (hp : p ∈ S.anchors) : ((H - S.height p : ℕ) : ℤ) = (H : ℤ) - S.height p :=
    Nat.cast_sub (hH p hp)
  constructor
  · rintro (⟨p, hp, hl, hh, hc⟩ | ⟨p, hp, hl, hh, hc⟩)
    · have hle : (S.height p : ℤ) ≤ H := by exact_mod_cast hH p hp
      exact ⟨hl, by omega, p, hp, hc⟩
    · rw [hcast p hp] at hh
      exact ⟨by omega, by omega, p, hp, hc⟩
  · rintro ⟨hl, hh, p, hp, hc⟩
    by_cases ht : u 0 < start + (S.height p : ℤ)
    · exact Or.inl ⟨p, hp, hl, ht, hc⟩
    · exact Or.inr ⟨p, hp, by omega, by rw [hcast p hp]; omega, hc⟩

theorem Boundary.prefix_constant {a : ℕ} (S : Boundary a) (start : ℤ) (k : ℕ)
    (hk : ∀ p ∈ S.anchors, S.height p = k) :
    S.prefix start = tailPrismCells start k S.footprints := by
  ext u
  simp only [Boundary.prefix, Boundary.footprints, Finset.mem_biUnion, mem_tailPrismCells]
  constructor
  · rintro ⟨p, hp, hl, hh, hc⟩
    rw [hk p hp] at hh
    exact ⟨hl, hh, p, hp, hc⟩
  · rintro ⟨hl, hh, p, hp, hc⟩
    exact ⟨p, hp, hl, by simpa only [hk p hp] using hh, hc⟩

theorem Boundary.tail_constant {a : ℕ} (S : Boundary a) (start : ℤ) (H k : ℕ)
    (hk : ∀ p ∈ S.anchors, S.height p = k) :
    S.tail start H = tailPrismCells (start + (k : ℤ)) (H - k) S.footprints := by
  ext u
  simp only [Boundary.tail, Boundary.footprints, Finset.mem_biUnion, mem_tailPrismCells]
  constructor
  · rintro ⟨p, hp, hl, hh, hc⟩
    rw [hk p hp] at hl hh
    exact ⟨hl, hh, p, hp, hc⟩
  · rintro ⟨hl, hh, p, hp, hc⟩
    exact ⟨p, hp, by simpa only [hk p hp] using hl, by simpa only [hk p hp] using hh, hc⟩

theorem stageRegion_eq_stable_and_active {a : ℕ} (ha : 0 < a) (base F G : Finset (Site 2))
    (stable input output : Boundary a) (start : ℤ) (H front back : ℕ)
    (hi : Disjoint stable.footprints input.footprints) (ho : Disjoint stable.footprints output.footprints)
    (hs : ∀ p ∈ stable.anchors, stable.height p ≤ H)
    (hin : input.prefix start = tailPrismCells start front F)
    (hout : output.tail start H = tailPrismCells (start + (H : ℤ) - (back : ℤ)) back G)
    (extra : Finset (Site 3)) :
    stageRegion base (stable.append input hi) (stable.append output ho) extra start H =
      SparseDetourStages.region base stable.footprints F G start H front back \ extra := by
  unfold stageRegion SparseDetourStages.region
  rw [stable.prefix_append input ha hi, stable.tail_append output ha ho, hin, hout,
    ← stable.reserves_of_stationary start H hs]
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

def Boundary.empty (a : ℕ) : Boundary a where
  anchors := ∅
  height _ := 0
  disjoint := by simp

def macroAnchorEmbedding (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) :
    Offset sizes ↪ Site 2 :=
  ⟨TypedParticle.macroCellAnchor p a, by
    intro o l he
    funext i
    apply Fin.ext
    have ht := congrFun he i
    change p i + ((a * (o i).val : ℕ) : ℤ) = p i + ((a * (l i).val : ℕ) : ℤ) at ht
    exact Nat.eq_of_mul_eq_mul_left ha (Int.ofNat_inj.mp (add_left_cancel ht))⟩

/-- The actual disjoint macro-packet as a boundary state of one literal type. -/
def Boundary.ofMacroGrid (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) (height : ℕ) : Boundary a where
  anchors := (Finset.univ : Finset (Offset sizes)).map (macroAnchorEmbedding p a ha sizes)
  height _ := height
  disjoint := by
    intro u hu v hv hne
    obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hv
    exact TypedParticle.macroGridCells_pairwiseDisjoint p a ha sizes trivial trivial
      (fun he => hne (congrArg (macroAnchorEmbedding p a ha sizes) he))

theorem Boundary.macro_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) (h : ℕ) :
    (Boundary.ofMacroGrid p a ha sizes h).footprints = (TypedParticle.macroGridBox p a sizes).finsetCells := by
  rw [← TypedParticle.macroGridCells_cover p a ha sizes]
  ext u
  simp only [Boundary.footprints, Boundary.ofMacroGrid, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hu⟩
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨o, ho, hu⟩
  · rintro ⟨o, ho, hu⟩
    exact ⟨_, Finset.mem_map.mpr ⟨o, ho, rfl⟩, hu⟩

def Boundary.inventory {a : ℕ} (S : Boundary a) (M : ℕ+) : TypedParticle.Inventory M :=
  TypedParticle.placedInventory M S.anchors (fun p => ⟨p, S.height p⟩)

theorem Boundary.append_inventory {a : ℕ} (S T : Boundary a) (ha : 0 < a) (M : ℕ+)
    (hc : Disjoint S.footprints T.footprints) :
    (S.append T hc).inventory M = S.inventory M + T.inventory M := by
  classical
  unfold Boundary.inventory
  simp only [TypedParticle.placedInventory_eq_sum]
  change (∑ p ∈ S.anchors ∪ T.anchors, _) = _
  have hdis := S.anchor_disjoint T ha hc
  rw [Finset.sum_union hdis]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    simp [Boundary.append, hp]
  · apply Finset.sum_congr rfl
    intro p hp
    have hn : p ∉ S.anchors := fun h => Finset.disjoint_left.mp hdis h hp
    simp [Boundary.append, hn]

theorem Boundary.macro_inventory (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) (h : ℕ) (M : ℕ+) :
    (Boundary.ofMacroGrid p a ha sizes h).inventory M =
      TypedParticle.placedInventory M (Finset.univ : Finset (Offset sizes))
        (fun o => ⟨TypedParticle.macroCellAnchor p a o, h⟩) := by
  unfold Boundary.inventory
  simp only [TypedParticle.placedInventory_eq_sum]
  change (∑ v ∈ (Finset.univ : Finset (Offset sizes)).map (macroAnchorEmbedding p a ha sizes), _) = _
  rw [Finset.sum_map]
  rfl

theorem Boundary.empty_prefix (a : ℕ) (start : ℤ) : (Boundary.empty a).prefix start = ∅ := by
  simp [Boundary.empty, Boundary.prefix]

theorem Boundary.empty_tail (a : ℕ) (start : ℤ) (H : ℕ) : (Boundary.empty a).tail start H = ∅ := by
  simp [Boundary.empty, Boundary.tail]

theorem Boundary.empty_footprints (a : ℕ) : (Boundary.empty a).footprints = ∅ := by
  simp [Boundary.empty, Boundary.footprints]



theorem tailPrismCells_zero {d : ℕ} (start : ℤ) (U : Finset (Site d)) :
    tailPrismCells start 0 U = ∅ := by
  ext u
  simp only [mem_tailPrismCells, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
  exact fun h => not_lt_of_ge h.1 h.2.1

theorem Boundary.fits_append {a H : ℕ} {S T : Boundary a} {base : Finset (Site 2)}
    (ha : 0 < a) (hcross : Disjoint S.footprints T.footprints)
    (hS : S.Fits base H) (hT : T.Fits base H) :
    (S.append T hcross).Fits base H := by
  have hsep := S.anchor_disjoint T ha hcross
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · simpa only [Boundary.append, if_pos hp] using hS p hp
  · have hn : p ∉ S.anchors := fun hs => Finset.disjoint_left.mp hsep hs hp
    simpa only [Boundary.append, if_neg hn] using hT p hp

theorem Boundary.fits_of_footprints {a H : ℕ} {S : Boundary a} {base : Finset (Site 2)}
    (hfoot : S.footprints ⊆ base) (hH : ∀ p ∈ S.anchors, S.height p ≤ H) :
    S.Fits base H :=
  fun p hp => ⟨hH p hp, fun _ hu => hfoot (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩)⟩

theorem Boundary.prefix_tail_disjoint_of_order {a : ℕ} (S T : Boundary a) (start : ℤ) (H : ℕ)
    (hanchors : S.anchors = T.anchors) (hheight : ∀ p ∈ S.anchors, S.height p ≤ T.height p) :
    Disjoint (S.prefix start) (T.tail start H) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hpU⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hqU⟩ := Finset.mem_biUnion.mp hv
  have hi := (mem_tailPrismCells _ _ _ u).mp hpU
  have ho := (mem_tailPrismCells _ _ _ u).mp hqU
  by_cases he : p = q
  · subst q
    have hh := Int.ofNat_le.mpr (hheight p hp)
    omega
  · exact Finset.disjoint_left.mp (S.disjoint hp (hanchors.symm ▸ hq) he) hi.2.2 ho.2.2

end ContinuousRectangleTilings.ParticleBoundaryStages


