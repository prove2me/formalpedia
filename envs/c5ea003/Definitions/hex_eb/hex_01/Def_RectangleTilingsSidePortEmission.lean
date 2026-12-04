-- Prove2me | Definitions.hex_eb.hex_01.Def_RectangleTilingsSidePortEmission
-- name    : RectangleTilingsSidePortEmission
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:29:43.671524+00:00
-- url     : https://prove2.me/theorems/eb01bfb4-17d6-540e-9575-6d956f61f80c
-- title:
--   RectangleTilingsSidePortEmission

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_90.hex_72.Def_RectangleTilingsHoleEventThree
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Literal side-port emission

The work carrier is a grid of macro squares. Each square keeps a literal
height at the lower or upper endpoint of the port. This realizes the side
port as a positive stage with an actual outgoing particle boundary.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages TypedParticle SparseDetours

def sidePortCarrierBoundary (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth : ℕ) : Boundary a :=
  { Boundary.ofMacroGrid p a ha sizes front with
    height := fun x => if (square a x).finsetCells ⊆ F then front + depth else front }

theorem sidePortCarrierBoundary_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth : ℕ) :
    (sidePortCarrierBoundary p a ha sizes F front depth).footprints =
      (macroGridBox p a sizes).finsetCells := Boundary.macro_footprints p a ha sizes front

theorem sidePortCarrierBoundary_aligned (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (lo hi : Fin 2 → ℕ)
    (hlo : ∀ i, lo i ≤ regularBoxWidth (macroGridBox p a sizes) i / a)
    (hhi : ∀ i, hi i ≤ regularBoxWidth (macroGridBox p a sizes) i / a) (front depth : ℕ) :
    let F := (regularBoxEnclosure (macroGridBox p a sizes) a lo hi).finsetCells
    let S := sidePortCarrierBoundary p a ha sizes F front depth
    F ⊆ S.footprints ∧ ∀ x ∈ S.anchors, ∀ v ∈ (square a x).finsetCells,
      v ∈ F → (square a x).finsetCells ⊆ F := by
  dsimp only
  rw [sidePortCarrierBoundary_footprints]
  refine ⟨regularBoxEnclosure_subset _ _ ha (macroGrid_thick p a sizes) lo hi hlo hhi, ?_⟩
  intro x hx v hv hF
  change x ∈ (Finset.univ : Finset (Offset sizes)).map _ at hx
  obtain ⟨o, _, he⟩ := Finset.mem_map.mp hx
  change macroCellAnchor p a o = x at he
  subst x
  change v ∈ (macroCellBox p a o).finsetCells at hv
  change (macroCellBox p a o).finsetCells ⊆ _
  rw [macroCellBox_eq_regularCell p a ha sizes] at hv ⊢
  exact regularBoxCell_meets_enclosure_subset _ _ ha lo hi hlo hhi _
    ⟨v, Finset.mem_inter.mpr ⟨hv, hF⟩⟩

theorem sidePortCarrierBoundary_height_at (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth : ℕ)
    (hWhole : ∀ x ∈ (sidePortCarrierBoundary p a ha sizes F front depth).anchors,
      ∀ v ∈ (square a x).finsetCells, v ∈ F → (square a x).finsetCells ⊆ F)
    {x v : Site 2} (hx : x ∈ (sidePortCarrierBoundary p a ha sizes F front depth).anchors)
    (hv : v ∈ (square a x).finsetCells) :
    (sidePortCarrierBoundary p a ha sizes F front depth).height x =
      if v ∈ F then front + depth else front := by
  by_cases hf : v ∈ F
  · simp only [sidePortCarrierBoundary, if_pos (hWhole x hx v hv hf), if_pos hf]
  · have hnot : ¬ (square a x).finsetCells ⊆ F := fun h => hf (h hv)
    simp only [sidePortCarrierBoundary, if_neg hnot, if_neg hf]

/-- The exact prefix represents the lower carrier and the port. The
same square cuts give the geometric output tails. -/
theorem sidePortCarrierBoundary_reserves (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (front depth rear : ℕ) (start : ℤ)
    (hF : F ⊆ (macroGridBox p a sizes).finsetCells)
    (hWhole : ∀ x ∈ (sidePortCarrierBoundary p a ha sizes F front depth).anchors,
      ∀ v ∈ (square a x).finsetCells, v ∈ F → (square a x).finsetCells ⊆ F) :
    let C := (macroGridBox p a sizes).finsetCells
    let S := sidePortCarrierBoundary p a ha sizes F front depth
    S.prefix start =
      tailPrismCells start front C ∪ tailPrismCells (start + (front : ℤ)) depth F ∧
    S.tail start (front + depth + rear) = holeEventTails C F start front depth rear := by
  let C := (macroGridBox p a sizes).finsetCells
  let S := sidePortCarrierBoundary p a ha sizes F front depth
  have hFoot : S.footprints = C := sidePortCarrierBoundary_footprints p a ha sizes F front depth
  have hAt {x v : Site 2} (hx : x ∈ S.anchors) (hv : v ∈ (square a x).finsetCells) :
      S.height x = if v ∈ F then front + depth else front :=
    sidePortCarrierBoundary_height_at p a ha sizes F front depth hWhole hx hv
  have hLookup (v : Site 2) (hv : v ∈ C) : ∃ x ∈ S.anchors, v ∈ (square a x).finsetCells := by
    rw [← hFoot] at hv
    exact Finset.mem_biUnion.mp hv
  have hCell {x v : Site 2} (hx : x ∈ S.anchors) (hv : v ∈ (square a x).finsetCells) : v ∈ C :=
    hFoot ▸ (Finset.mem_biUnion.mpr ⟨x, hx, hv⟩ : v ∈ S.footprints)
  change S.prefix start = _ ∧ S.tail start (front + depth + rear) = _
  constructor
  · ext u
    let v : Site 2 := fun j => u j.succ
    constructor
    · intro hu
      obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
      have hh' := hAt hx hv
      by_cases he : u 0 < start + (front : ℤ)
      · exact Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, he, hCell hx hv⟩)
      · by_cases hf : v ∈ F
        · rw [if_pos hf] at hh'
          rw [hh', Nat.cast_add] at hh
          exact Finset.mem_union_right _ ((mem_tailPrismCells _ _ _ u).mpr ⟨by omega, by omega, hf⟩)
        · rw [if_neg hf] at hh'
          rw [hh'] at hh
          contradiction
    · intro hu
      have hAdd (hv : v ∈ C) (hl : start ≤ u 0)
          (hh : u 0 < start + ((if v ∈ F then front + depth else front : ℕ) : ℤ)) :
          u ∈ S.prefix start := by
        obtain ⟨x, hx, hxs⟩ := hLookup v hv
        exact Finset.mem_biUnion.mpr ⟨x, hx,
          (mem_tailPrismCells _ _ _ u).mpr ⟨hl, by simpa only [hAt hx hxs] using hh, hxs⟩⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        apply hAdd hv hl
        split <;> push_cast <;> omega
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        apply hAdd (hF hv) (by omega)
        rw [if_pos hv, Nat.cast_add]
        omega
  · ext u
    let v : Site 2 := fun j => u j.succ
    constructor
    · intro hu
      obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
      have he := hAt hx hv
      by_cases hf : v ∈ F
      · rw [if_pos hf] at he
        simp only [he, Nat.add_sub_cancel_left] at hl hh
        exact Finset.mem_union_right _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hf⟩)
      · rw [if_neg hf] at he
        simp only [he, Nat.add_assoc, Nat.add_sub_cancel_left] at hl hh
        exact Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, hh, Finset.mem_sdiff.mpr ⟨hCell hx hv, hf⟩⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        obtain ⟨hvC, hvF⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨x, hx, hxs⟩ := hLookup v hvC
        have he : S.height x = front := (hAt hx hxs).trans (if_neg hvF)
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hx, (mem_tailPrismCells _ _ _ u).mpr ⟨?_, ?_, hxs⟩⟩
        · simpa only [he] using hl
        · simpa only [he, Nat.add_assoc, Nat.add_sub_cancel_left] using hh
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
        obtain ⟨x, hx, hxs⟩ := hLookup v (hF hv)
        have he : S.height x = front + depth := (hAt hx hxs).trans (if_pos hv)
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hx, (mem_tailPrismCells _ _ _ u).mpr ⟨?_, ?_, hxs⟩⟩
        · simpa only [he] using hl
        · simpa only [he, Nat.add_sub_cancel_left] using hh

private theorem sidePortBoundary_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) {a : ℕ}
    (ha : Nat.ModEq (M : ℕ) a 1) (start : ℤ) (hstart : start ≡ 0 [ZMOD (M : ℕ)])
    (S : Boundary a) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (S.prefix start) :=
  bottomPortBoundary_inventory_charge hP M hM S.anchors (square a) S.height start ha hstart S rfl

/-- Absorb one literal side port inside a protected period-divisible
macro carrier. The output keeps the two physical heights of the event. -/
theorem TwoAxisCondition.exists_sidePortCarrierEmission_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2) (lo hi : Fin 2 → ℕ)
      (start : ℤ) (front depth rear : ℕ),
      let B := macroGridBox p a sizes
      let F := (regularBoxEnclosure B a lo hi).finsetCells
      let S := sidePortCarrierBoundary p a ha sizes F front depth
      (∀ i, lo i ≤ regularBoxWidth B i / a) →
      (∀ i, hi i ≤ regularBoxWidth B i / a) →
      (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, ((M : ℕ) : ℤ) ∣ B.upper i - B.lower i) →
      (front = 0 ∨ C ≤ front) → C ≤ front + depth + rear →
      Nat.ModEq (M : ℕ) a 1 → start ≡ 0 [ZMOD (M : ℕ)] →
        let lower := tailPrismCells start front B.finsetCells
        let hole := tailPrismCells (start + (front : ℤ)) depth F
        S.Fits B.finsetCells (front + depth + rear) ∧
          S.prefix start = lower ∪ hole ∧
          S.tail start (front + depth + rear) = holeEventTails B.finsetCells F start front depth rear ∧
          Disjoint lower hole ∧ Disjoint (lower ∪ hole) (S.tail start (front + depth + rear)) ∧
          (lower ∪ hole) ∪ S.tail start (front + depth + rear) =
            tailPrismCells start (front + depth + rear) B.finsetCells ∧
          FiniteRegionTiling P lower ∧
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
            finiteRegionCharge P hole ∧
          finiteRegionCharge P (S.tail start (front + depth + rear)) = -finiteRegionCharge P hole := by
  obtain ⟨C, hfill⟩ := hP.exists_holeEvent_threshold_three M hM
  refine ⟨C, fun p a ha sizes lo hi start front depth rear hlo hhi hB hPeriod hFront hH hPhase hStart => ?_⟩
  let B := macroGridBox p a sizes
  let F := (regularBoxEnclosure B a lo hi).finsetCells
  let S := sidePortCarrierBoundary p a ha sizes F front depth
  let lower := tailPrismCells start front B.finsetCells
  let hole := tailPrismCells (start + (front : ℤ)) depth F
  have hFoot := sidePortCarrierBoundary_footprints p a ha sizes F front depth
  obtain ⟨hF, hWhole⟩ := sidePortCarrierBoundary_aligned p a ha sizes lo hi hlo hhi front depth
  have hSub : F ⊆ B.finsetCells := hF.trans (le_of_eq hFoot)
  obtain ⟨hPrefix, hTail⟩ := sidePortCarrierBoundary_reserves p a ha sizes F front depth rear start hSub hWhole
  obtain ⟨hTiling, hPrefixCharge, hTailCharge⟩ := hfill B F hSub hB hPeriod start front depth rear hFront hH
  obtain ⟨hLowerHole, hHT, hC⟩ := holeEvent_partition B.finsetCells F hSub start front depth rear
  have hFits : S.Fits B.finsetCells (front + depth + rear) := by
    apply S.fits_of_footprints (le_of_eq hFoot)
    intro x _
    change (if (square a x).finsetCells ⊆ F then front + depth else front) ≤ front + depth + rear
    split <;> omega
  refine ⟨hFits, hPrefix, hTail, hLowerHole, ?_, ?_, hTiling, ?_, ?_⟩
  · rwa [hTail]
  · rwa [hTail]
  · rw [sidePortBoundary_charge hP M hM hPhase start hStart, hPrefix]
    exact hPrefixCharge
  · rwa [hTail]









end ContinuousRectangleTilings


