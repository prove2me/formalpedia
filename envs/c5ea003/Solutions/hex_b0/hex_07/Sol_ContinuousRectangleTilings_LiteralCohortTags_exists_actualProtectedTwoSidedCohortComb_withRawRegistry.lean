-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_actualProtectedTwoSidedCohortComb_withRawRegistry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:31:41.937499+00:00
-- url     : https://prove2.me/submissions/7f2be6d7-d992-4b27-95b0-56fef72cd3f1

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Theorems.hex_39.hex_34.Thm_ContinuousRectangleTilings_TwoSidedCohortComb_physical_disjoint_transverseLead
import Theorems.hex_ba.hex_e0.Thm_ContinuousRectangleTilings_exists_protectedTwoSidedCombFamily_of_short_axes
import Theorems.hex_54.hex_34.Thm_ContinuousRectangleTilings_exists_inwardRegularCombShelves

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

theorem mem_blockedCohortMeshLabels_of_interval {ι : Type*} {S : Finset ι}
    {B : ι → HalfOpenLatticeBox 3} {T : ℕ} {axis : Fin 3} {t : ι} (ht : t ∈ S)
    {x : ℤ} (hx : (B t).lower axis ≤ x ∧ x < (B t).upper axis) :
    x / gridPitch T ∈ blockedCohortMeshLabels S B T axis :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨x, Finset.mem_Ico.mpr hx, rfl⟩⟩

theorem gridRoom_interval_ediv (T : ℕ) (hT : 0 < T) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hx : (placedGridRoom T p).lower j ≤ x ∧ x < (placedGridRoom T p).upper j) :
    x / gridPitch T = p j := by
  have hT' : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  have hlo : p j ≤ x / gridPitch T := (Int.le_ediv_iff_mul_le hp).mpr hx.1
  have hhi : x / gridPitch T < p j + 1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by
    rw [add_mul, one_mul]
    have hh := hx.2
    change x < p j * gridPitch T + 3 * (T : ℤ) at hh
    dsimp only [gridPitch] at *
    omega)
  omega



namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Exact native lead clearance for the two possible riser orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton




/-- An actual native lead is disjoint from the whole late regular
comb. Its registered room may touch it through the exact mouth.
The deck excludes the old-zero intervals of the frozen native boxes. -/
theorem TwoSidedCohortComb.physical_disjoint_nativeWideLead {n : ℕ}
    (W : TwoSidedCohortComb n) (T : ℕ) (hT : 0 < T)
    (e : Fin 3 ≃ Fin 3) (he₀ : e 0 = 1) (he₁ : e 1 = 2) (he₂ : e 2 = 0)
    {ι : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (p : ι) (hp : p ∈ I)
    (q : Site 3) (side : Bool)
    (hFit : (R p).lower 0 ≤ (placedGridRoom T q).lower 0 ∧
      (placedGridRoom T q).upper 0 ≤ (R p).upper 0)
    (hDeck : W.level ∉ blockedCohortMeshLabels I R T 0)
    (hSite : ∀ j, W.label j = q 1 → W.roomSite (PrivateCohortComb.terminal j) = reindexSite e q) :
    Disjoint (W.physical T hT).arena
      ((nativeWideLeadTube (R p) T q side false).reindex e).finsetCells := by
  let lead := (nativeWideLeadTube (R p) T q side false).reindex e
  apply W.physical_disjoint_transverseLead T hT lead (q 1)
  · intro x hx
    apply gridRoom_interval_ediv T hT q 1 (x 0)
    simpa [lead, HalfOpenLatticeBox.reindex, he₀, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab]
      using hx 0
  · intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hu
    have hx' := Finset.mem_Ico.mp hx
    have hR : (placedGridRoom T q).lower 0 ≤ x ∧ x < (placedGridRoom T q).upper 0 := by
      simpa [lead, HalfOpenLatticeBox.reindex, he₂, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab]
        using hx'
    exact hDeck (he ▸ mem_blockedCohortMeshLabels_of_interval hp
      ⟨hFit.1.trans hR.1, hR.2.trans_le hFit.2⟩)
  · intro j hj
    change lead.upper 1 ≤ (placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j))).lower 1 ∨
      (placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j))).upper 1 ≤ lead.lower 1
    rw [hSite j hj]
    have hRoom : placedGridRoom T (reindexSite e q) = (placedGridRoom T q).reindex e := rfl
    rw [hRoom]
    change (nativeWideLeadTube (R p) T q side false).upper (e 1) ≤ (placedGridRoom T q).lower (e 1) ∨
      (placedGridRoom T q).upper (e 1) ≤ (nativeWideLeadTube (R p) T q side false).lower (e 1)
    rw [he₁]
    cases side
    · left
      simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
    · right
      simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]


end ContinuousRectangleTilings

end

/-! Select disjoint two-sided combs around long stationary obstacles and actual native leads. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- Place the genuine regular combs through the supplied terminal grid
sites. A native tube may touch a selected terminal but cannot meet the
comb. Each riser uses its private transverse label, and every deck
uses a coordinate away from the raw native boxes. -/
theorem exists_transverseTwoSidedCombFamily_avoidingLeads
    {κ ι ρ : Type} [Fintype κ] [Fintype ι]
    (e : Fin 3 ≃ Fin 3) (he₀ : e 0 = 1) (he₁ : e 1 = 2) (he₂ : e 2 = 0)
    (n : κ → ℕ) (members : κ → Finset ι) (q : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → reindexSite e (q t) ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => q i 1))
    (obstacles : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (width : ℕ)
    (hShort : ∀ o ∈ obstacles, ∀ j ≠ long o, (obstacle o).upper j - (obstacle o).lower j ≤ (width : ℤ))
    (leadIdx : Finset ι) (raw : ι → HalfOpenLatticeBox 3) (side : ι → Bool) (rawWidth : ℕ)
    (hRaw : ∀ p ∈ leadIdx, (raw p).upper 0 - (raw p).lower 0 ≤ (rawWidth : ℤ))
    (hLeadFit : ∀ p ∈ leadIdx, (raw p).lower 0 ≤ (placedGridRoom T (q p)).lower 0 ∧
      (placedGridRoom T (q p)).upper 0 ≤ (raw p).upper 0)
    (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + ((obstacles.card * width : ℕ) : ℤ) +
      ((leadIdx.card * rawWidth : ℕ) : ℤ) + (Fintype.card ι : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) + (Fintype.card ι : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hPrivateX : ∀ c t, t ∈ members c → q t 1 ∉
      blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) obstacle T 0)
    (hPrivateY : ∀ c t, t ∈ members c → q t 2 ∉
      blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) obstacle T 1) :
    let lead (p : ι) := nativeWideLeadTube (raw p) T (q p) (side p) false
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = reindexSite e (q (order c j).val)) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (obstacle o).finsetCells))) ∧
      (∀ c p, p ∈ leadIdx → Disjoint ((W c).physical T hT).arena ((lead p).reindex e).finsetCells) := by
  intro lead
  let blocked := blockedCohortMeshLabels leadIdx raw T 0
  have hb : blocked.card ≤ leadIdx.card * rawWidth := blockedCohortMeshLabels_card_le leadIdx raw T rawWidth 0 hRaw
  have hInjective : Function.Injective (fun i => reindexSite e (q i) 0) := by
    simpa only [reindexSite_apply, he₀] using hX
  obtain ⟨W, order, hTerm, hInside, hApart, hDeck, hAvoid⟩ :=
    exists_protectedTwoSidedCombFamily_of_short_axes n members (fun i => reindexSite e (q i))
      T hT grid hMembers hSites hSeparate hInjective obstacles obstacle long width hShort blocked
      deckLo deckHi spineLo spineHi (by have h := Int.ofNat_le.mpr hb; omega) hSpineRoom hDeckGrid hSpineGrid
      (by simpa only [reindexSite_apply, he₀] using hPrivateX) (by simpa only [reindexSite_apply, he₁] using hPrivateY)
  refine ⟨W, order, hTerm, hInside, hApart, hAvoid, ?_⟩
  intro c p hp
  apply (W c).physical_disjoint_nativeWideLead T hT e he₀ he₁ he₂ leadIdx raw p hp (q p) (side p)
    (hLeadFit p hp) (hDeck c)
  intro j hj
  have hx : (W c).label j = q (order c j).val 1 := by
    simpa only [TwoSidedCohortComb.roomSite, PrivateCohortComb.terminal, reindexSite_apply, he₀]
      using congrFun (hTerm c j) 0
  have he := hX (hx.symm.trans hj)
  simpa only [he] using hTerm c j


end ContinuousRectangleTilings

end

/-! Select a full interior grid independently of where either comb shelf lies. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual grid enclosure leaves one common interior fat margin.
Its shelf capacity is global. An actual leaf room requires the same
fixed margin at each wall, independently of the number of cohorts. -/
theorem exists_twoSidedCombGrid (B : HalfOpenLatticeBox 3)
    (T fat : ℕ) (reserve : Fin 3 → ℕ) (hT : 0 < T)
    (hWidth : ∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch T ≤ B.upper j - B.lower j) :
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, B.lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
        grid.upper j * gridPitch T + (fat : ℤ) ≤ B.upper j) ∧
      (∀ j, grid.lower j ≤ grid.upper j - (reserve j : ℤ)) ∧
      ∀ p : Site 3,
        (∀ j, B.lower j + (fat : ℤ) + gridPitch T ≤ (placedGridRoom T p).lower j ∧
          (placedGridRoom T p).upper j + (fat : ℤ) + gridPitch T ≤ B.upper j) →
        p ∈ grid.cells := by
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
  have hSiteU (j : Fin 3) : p j < grid.upper j := by
    apply (Int.mul_lt_mul_right hp).mp
    have hu := (hU j).1
    have h := (hSite j).2
    change p j * pitch + 3 * (T : ℤ) + (fat : ℤ) + pitch ≤ B.upper j at h
    have ht := Int.natCast_nonneg T
    omega
  exact fun j => ⟨hSiteL j, hSiteU j⟩

end ContinuousRectangleTilings

end

/-! The actual gap between distinct wide native room and tube labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem placedGridRoom_axisGap_of_lt {T : ℕ} (p q : Site 3) (j : Fin 3) (h : p j < q j) :
    (placedGridRoom T p).upper j + (T : ℤ) ≤ (placedGridRoom T q).lower j := by
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hp : 0 ≤ gridPitch T := by simp only [gridPitch]; omega
  have hd := mul_le_mul_of_nonneg_right (show p j + 1 ≤ q j by omega) hp
  rw [add_mul, one_mul] at hd
  change p j * gridPitch T + 3 * (T : ℤ) + (T : ℤ) ≤ q j * gridPitch T
  calc
    _ = p j * gridPitch T + gridPitch T := by unfold gridPitch; ring
    _ ≤ _ := hd





end ContinuousRectangleTilings

end

/-! Reserve actual regular comb terminals inside prescribed array compartments. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every local candidate list has enough labels to avoid all chosen
earlier labels. The prescribed lists may differ between requests. -/
theorem exists_injectiveLabels_from_localPools {ι : Type} [Fintype ι]
    (pool : ι → Finset ℤ) (hCard : ∀ i, Fintype.card ι ≤ (pool i).card) :
    ∃ x : ι → ℤ, Function.Injective x ∧ ∀ i, x i ∈ pool i := by
  classical
  have pass (S : Finset ι) : ∃ x : ι → ℤ, (S : Set ι).InjOn x ∧ ∀ i ∈ S, x i ∈ pool i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨x, hInj, hOld⟩ := ih
      have hProper : S ⊂ (Finset.univ : Finset ι) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hi (h.symm ▸ Finset.mem_univ _)⟩
      have hLess : (S.image x).card < (pool i).card := by
        have h := Finset.card_lt_card hProper
        rw [Finset.card_univ] at h
        exact Finset.card_image_le.trans_lt (h.trans_le (hCard i))
      obtain ⟨y, hy, hNew⟩ := Finset.exists_mem_notMem_of_card_lt_card hLess
      have hDistinct (j : ι) (hj : j ∈ S) : y ≠ x j :=
        fun h => hNew (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
      refine ⟨Function.update x i y, ?_, ?_⟩
      · intro u hu v hv he
        change u ∈ insert i S at hu
        change v ∈ insert i S at hv
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hv | hv
          · exact hv.symm
          · have hh : v ≠ i := fun h => hi (h ▸ hv)
            exact (hDistinct _ hv (by simpa [Function.update_of_ne hh] using he)).elim
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            have hh : u ≠ i := fun h => hi (h ▸ hu)
            exact (hDistinct _ hu (by simpa [Function.update_of_ne hh] using he.symm)).elim
          · have hu' : u ≠ i := fun h => hi (h ▸ hu)
            have hv' : v ≠ i := fun h => hi (h ▸ hv)
            exact hInj hu hv (by simpa [Function.update_of_ne hu', Function.update_of_ne hv'] using he)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa using hy
        · have h : u ≠ i := fun h => hi (h ▸ hu)
          simpa only [Function.update_of_ne h] using hOld _ hu
  obtain ⟨x, hInj, hPool⟩ := pass Finset.univ
  exact ⟨x, fun _ _ h => hInj (Finset.mem_univ _) (Finset.mem_univ _) h, fun i => hPool i (Finset.mem_univ _)⟩

/-- Choose actual full regular grid rooms inside their own assigned
compartments, with cardinality-controlled forbidden labels and a
globally private lateral label. A compartment can be an exact array
row/column intersection with properly reserved physical margins. -/
theorem exists_regularArrayRooms_in_assignedCompartments {ι : Type} [Fintype ι]
    (B : ι → HalfOpenLatticeBox 3) (T margin : ℕ) (hT : 0 < T)
    (blocked : Fin 3 → Finset ℤ)
    (hSpace : ∀ i j, 2 * (margin : ℤ) +
      ((Fintype.card ι : ℤ) + (blocked j).card + 3) * gridPitch T ≤ (B i).upper j - (B i).lower j) :
    ∃ q : ι → Site 3,
      (Function.Injective fun i => q i 1) ∧ (∀ i j, q i j ∉ blocked j) ∧
      (∀ i j, (B i).lower j + (margin : ℤ) ≤ (placedGridRoom T (q i)).lower j ∧
        (placedGridRoom T (q i)).upper j + (margin : ℤ) ≤ (B i).upper j) ∧
      Pairwise fun i k => (placedGridRoom T (q i)).SeparatedBy (placedGridRoom T (q k)) (T : ℤ) := by
  classical
  let reserve (j : Fin 3) := Fintype.card ι + (blocked j).card + 1
  choose grid hBox hCapacity _ using fun i => exists_inwardRegularCombShelves (B i) T margin reserve hT
    (fun j => by simpa [reserve, Nat.cast_add, add_assoc] using hSpace i j)
  let pool (i : ι) (j : Fin 3) := Finset.Ico ((grid i).lower j) ((grid i).upper j) \ blocked j
  have hPool (i : ι) (j : Fin 3) : Fintype.card ι + 1 ≤ (pool i j).card := by
    have hSub : Finset.Ico ((grid i).lower j) ((grid i).upper j) ⊆ pool i j ∪ blocked j := by
      intro x hx
      by_cases h : x ∈ blocked j
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [Int.card_Ico] at h
    have ha := hCapacity i j
    simp only [reserve, Nat.cast_add, Nat.cast_one] at ha
    omega
  obtain ⟨label, hInjective, hLabel⟩ := exists_injectiveLabels_from_localPools (fun i => pool i 1)
    (fun i => (Nat.le_succ _).trans (hPool i 1))
  have hChoice (i : ι) (j : Fin 3) : (pool i j).Nonempty :=
    Finset.card_pos.mp ((Nat.succ_pos _).trans_le (hPool i j))
  let q (i : ι) (j : Fin 3) : ℤ := if j = 1 then label i else (hChoice i j).choose
  have hq (i : ι) (j : Fin 3) : q i j ∈ pool i j := by
    by_cases h : j = 1
    · subst j
      simpa only [q, if_true] using hLabel i
    · simpa only [q, if_neg h] using (hChoice i j).choose_spec
  have hInj : Function.Injective fun i => q i 1 := by simpa [q] using hInjective
  refine ⟨q, hInj, fun i j => (Finset.mem_sdiff.mp (hq i j)).2, ?_, ?_⟩
  · intro i j
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hq i j)).1
    have hp : 0 < gridPitch T := by unfold gridPitch; positivity
    have hl := Int.mul_le_mul_of_nonneg_right hlo hp.le
    have hu := Int.mul_le_mul_of_nonneg_right (show q i j + 1 ≤ (grid i).upper j by omega) hp.le
    rw [add_mul, one_mul] at hu
    have hf := hBox i j
    have ht := Int.natCast_nonneg T
    simp only [placedGridRoom]
    unfold gridPitch at hp hu ⊢ hf hl
    exact ⟨by omega, by omega⟩
  · intro i k hne
    obtain h | h := lt_or_gt_of_ne (show q i 1 ≠ q k 1 from fun h => hne (hInj h))
    · exact ⟨1, Or.inl (placedGridRoom_axisGap_of_lt (q i) (q k) 1 h)⟩
    · exact ⟨1, Or.inr (placedGridRoom_axisGap_of_lt (q k) (q i) 1 h)⟩

end ContinuousRectangleTilings

end

/-! Each actual physical cut has its exact native endpoints and one array room. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)









theorem cohortCombMembers_card (z : Cut S level len start top) :
    (cohortCombMembers S level len start top z).card = (groups S level len start top z).card + 1 := by
  classical
  have hDis : Disjoint ((groups S level len start top z).image
      (Sum.inl : Slot S level len start top → CohortTerminal S level len start top)) {Sum.inr z} := by
    apply Finset.disjoint_left.mpr
    simp
  rw [cohortCombMembers, Finset.card_union_of_disjoint hDis, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_singleton]

theorem cohortCombMembers_pairwise :
    Pairwise fun z u => Disjoint (cohortCombMembers S level len start top z) (cohortCombMembers S level len start top u) := by
  intro z u hne
  apply Finset.disjoint_left.mpr
  rintro (t | t) hz hu
  · exact hne (Subtype.ext (((inl_mem_cohortCombMembers S level len start top).mp hz).symm.trans
      ((inl_mem_cohortCombMembers S level len start top).mp hu)))
  · exact hne (((inr_mem_cohortCombMembers S level len start top).mp hz).symm.trans
      ((inr_mem_cohortCombMembers S level len start top).mp hu))



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The regular comb registers both frozen native rooms and stationary rods. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

variable {V ρ : Type} [Fintype V]



private theorem mem_nativeMixed_label_left (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3)
    (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (mesh : ℕ) (p : ℤ) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    p ∈ blockedCohortMeshLabels (reg.filter fun r => axis r ≠ 0) box mesh 0 ↔
      p ∈ blockedCohortMeshLabels (S.filter fun r => long r ≠ 1) obstacle mesh 1 := by
  classical
  intro e reg box axis
  have hel (v : V) : axis (.inl v) = 0 := by
    change e.symm 1 = 0
    rw [Equiv.symm_apply_eq]
    simp [e]
  have her (r : ρ) : axis (.inr r) = 0 ↔ long r = 1 := by
    change e.symm (long r) = 0 ↔ _
    rw [Equiv.symm_apply_eq]
    simp [e]
  simp only [blockedCohortMeshLabels, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨v | r, ⟨hr, haxis⟩, hp⟩
    · exact (haxis (hel v)).elim
    · refine ⟨r, ⟨Finset.inr_mem_disjSum.mp hr, fun h => haxis ((her r).mpr h)⟩, ?_⟩
      simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_zero] using hp
  · rintro ⟨r, ⟨hr, haxis⟩, hp⟩
    refine ⟨.inr r, ⟨Finset.inr_mem_disjSum.mpr hr, fun h => haxis ((her r).mp h)⟩, ?_⟩
    simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_zero] using hp

private theorem mem_nativeMixed_label_right (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3)
    (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (mesh : ℕ) (p : ℤ) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    p ∈ blockedCohortMeshLabels (reg.filter fun r => axis r = 0) box mesh 1 ↔
      p ∈ blockedCohortMeshLabels Finset.univ raw mesh 2 ∨
        p ∈ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2 := by
  classical
  intro e reg box axis
  have hel (v : V) : axis (.inl v) = 0 := by
    change e.symm 1 = 0
    rw [Equiv.symm_apply_eq]
    simp [e]
  have her (r : ρ) : axis (.inr r) = 0 ↔ long r = 1 := by
    change e.symm (long r) = 0 ↔ _
    rw [Equiv.symm_apply_eq]
    simp [e]
  simp only [blockedCohortMeshLabels, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨v | r, ⟨hr, haxis⟩, hp⟩
    · exact Or.inl ⟨v, Finset.mem_univ _, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inl, e, cohortRoutingAxes_one] using hp⟩
    · exact Or.inr ⟨r, ⟨Finset.inr_mem_disjSum.mp hr, (her r).mp haxis⟩, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_one] using hp⟩
  · rintro (⟨v, hv, hp⟩ | ⟨r, ⟨hr, haxis⟩, hp⟩)
    · exact ⟨.inl v, ⟨Finset.inl_mem_disjSum.mpr hv, hel v⟩, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inl, e, cohortRoutingAxes_one] using hp⟩
    · exact ⟨.inr r, ⟨Finset.inr_mem_disjSum.mpr hr, (her r).mpr haxis⟩, by
        simpa only [box, HalfOpenLatticeBox.reindex, Sum.elim_inr, e, cohortRoutingAxes_one] using hp⟩

/-- The two actual late labels satisfy the exclusions of the complete
comb registry, including every native room and every stationary rod. -/
theorem nativeLead_labels_avoid_mixed_registry
    (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3) (obstacle : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (mesh : ℕ) (old q : Site 3)
    (hKeep : q 1 = old 1)
    (hOld : old 1 ∉ stationaryLeadBans S obstacle long mesh 1)
    (hRaw : q 2 ∉ blockedCohortMeshLabels Finset.univ raw mesh 2)
    (hRay : q 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    q 1 ∉ blockedCohortMeshLabels (reg.filter fun r => axis r ≠ 0) box mesh 0 ∧
      q 2 ∉ blockedCohortMeshLabels (reg.filter fun r => axis r = 0) box mesh 1 := by
  intro e reg box axis
  constructor
  · intro h
    have hEquiv :
        q 1 ∈ blockedCohortMeshLabels (reg.filter fun r => axis r ≠ 0) box mesh 0 ↔
          q 1 ∈ blockedCohortMeshLabels (S.filter fun r => long r ≠ 1) obstacle mesh 1 :=
      mem_nativeMixed_label_left S raw obstacle long mesh (q 1)
    apply hOld
    simpa only [stationaryLeadBans, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, hKeep] using hEquiv.mp h
  · intro h
    have hEquiv :
        q 2 ∈ blockedCohortMeshLabels (reg.filter fun r => axis r = 0) box mesh 1 ↔
          q 2 ∈ blockedCohortMeshLabels Finset.univ raw mesh 2 ∨
            q 2 ∈ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2 :=
      mem_nativeMixed_label_right S raw obstacle long mesh (q 2)
    exact (hEquiv.mp h).elim hRaw hRay

theorem nativeMixedRegistry_short_widths
    (S : Finset ρ) (raw : V → HalfOpenLatticeBox 3) (obstacle : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (rawWidth stationaryWidth : ℕ)
    (hRaw : ∀ v j, (raw v).upper j - (raw v).lower j ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ)) :
    let e := cohortRoutingAxes
    let reg := (Finset.univ : Finset V).disjSum S
    let box := fun r => (Sum.elim raw obstacle r).reindex e
    let axis := fun r => e.symm (nativeMixedObstacleAxis long r)
    ∀ r ∈ reg, ∀ j ≠ axis r, (box r).upper j - (box r).lower j ≤ ((max rawWidth stationaryWidth : ℕ) : ℤ) := by
  intro e reg box axis r hr j hj
  cases r with
  | inl v =>
    exact (hRaw v (e j)).trans (Int.ofNat_le.mpr (le_max_left _ _))
  | inr r =>
    have hj' : e j ≠ long r := by
      intro he
      apply hj
      change j = e.symm (long r)
      rw [← he, Equiv.symm_apply_apply]
    exact (hShort r (Finset.inr_mem_disjSum.mp hr) (e j) hj').trans
      (Int.ofNat_le.mpr (le_max_right _ _))

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Place the literal event cohorts and their assigned array rooms with a two-sided comb. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- Route every literal cohort with its actual old native endpoints
and one genuinely selected array room. The array compartment need
only have the displayed clear regular-grid space. -/
theorem exists_actualTwoSidedCohortCombFamily_withArrayRooms {ι ρ : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (T margin : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3) :
    ∀ (native : Slot S level len start top → Site 3)
      (raw : Slot S level len start top → HalfOpenLatticeBox 3)
      (side : Slot S level len start top → Bool)
      (compartment : Cut S level len start top → HalfOpenLatticeBox 3)
      (I : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
      (width rawWidth : ℕ) (deckLo deckHi spineLo spineHi : ℤ),
    let e := cohortRoutingAxes
    let slots := (Finset.univ : Finset (Slot S level len start top))
    let cuts := (Finset.univ : Finset (Cut S level len start top))
    let banX := blockedCohortMeshLabels (I.filter fun p => long p ≠ 0) obstacle T 0
    let banY := blockedCohortMeshLabels (I.filter fun p => long p = 0) obstacle T 1
    let blocked (j : Fin 3) := if j = 1 then banX ∪ slots.image (fun t => native t 1) else if j = 2 then banY else ∅
    (Function.Injective fun t => native t 1) →
    (∀ t, reindexSite e (native t) ∈ grid.cells ∧
      native t 1 ∉ banX ∧ native t 2 ∉ banY) →
    (∀ t, (raw t).upper 0 - (raw t).lower 0 ≤ (rawWidth : ℤ) ∧
      (raw t).lower 0 ≤ (placedGridRoom T (native t)).lower 0 ∧
      (placedGridRoom T (native t)).upper 0 ≤ (raw t).upper 0) →
    (∀ o ∈ I, ∀ j ≠ long o, (obstacle o).upper j - (obstacle o).lower j ≤ (width : ℤ)) →
    (∀ z j, 2 * (margin : ℤ) + ((cuts.card : ℤ) + (blocked j).card + 3) * gridPitch T ≤
      (compartment z).upper j - (compartment z).lower j) →
    (∀ z (q : Site 3), (placedGridRoom T q).IsNestedIn (compartment z) →
      reindexSite e q ∈ grid.cells) →
    deckLo + (cuts.card : ℤ) + ((I.card * width : ℕ) : ℤ) + ((slots.card * rawWidth : ℕ) : ℤ) + (Fintype.card (CohortTerminal S level len start top) : ℤ) ≤ deckHi →
    spineLo + 1 + ((I.card * width : ℕ) : ℤ) + (Fintype.card (CohortTerminal S level len start top) : ℤ) ≤ spineHi →
    grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2 →
    grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1 →
    ∃ array : Cut S level len start top → Site 3,
      let n (z : Cut S level len start top) := (groups S level len start top z).card
      let site : CohortTerminal S level len start top → Site 3 := Sum.elim native array
      let members := cohortCombMembers S level len start top
      ∃ (W : ∀ z, TwoSidedCohortComb (n z)) (order : ∀ z, Fin (n z + 1) ≃ ↥(members z)),
        (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite e (site (order z j).val)) ∧
        (∀ z j, (compartment z).lower j + (margin : ℤ) ≤ (placedGridRoom T (array z)).lower j ∧
          (placedGridRoom T (array z)).upper j + (margin : ℤ) ≤ (compartment z).upper j) ∧
        (∀ z, ((W z).physical T hT).arena ⊆
          (stretchedLatticeBox (fun _ t => t * gridPitch T) grid).finsetCells) ∧
        (Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) ∧
        (∀ z, Disjoint ((W z).physical T hT).arena (I.biUnion fun p => (obstacle p).finsetCells)) ∧
        ∀ z t, Disjoint ((W z).physical T hT).arena ((nativeWideLeadTube (raw t) T (native t) (side t) false).reindex e).finsetCells := by
  classical
  intro native raw side compartment I obstacle long width rawWidth deckLo deckHi spineLo spineHi
    e slots cuts banX banY blocked hNat hNative hRaw hShort hSpace hComp hDeck hSpine hDeckGrid hSpineGrid
  obtain ⟨array, hArray, hBan, hArrayBounds, _⟩ :=
    exists_regularArrayRooms_in_assignedCompartments compartment T margin hT blocked
      (fun z j => by simpa only [cuts, Finset.card_univ] using hSpace z j)
  let n := fun z : Cut S level len start top => (groups S level len start top z).card
  let site : CohortTerminal S level len start top → Site 3 := Sum.elim native array
  let members := cohortCombMembers S level len start top
  let active := slots.image (Sum.inl : Slot S level len start top → CohortTerminal S level len start top)
  let allRaw := Sum.elim raw (fun _ : Cut S level len start top => grid)
  let allSide := Sum.elim side (fun _ : Cut S level len start top => false)
  have hArrayNest (z : Cut S level len start top) : (placedGridRoom T (array z)).IsNestedIn (compartment z) := by
    intro j
    have h := hArrayBounds z j
    have hTz : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    refine ⟨by omega, ?_, by omega⟩
    simp only [placedGridRoom]
    omega
  have hBannedX (z : Cut S level len start top) : array z 1 ∉ banX ∪ slots.image (fun t => native t 1) := by
    simpa only [blocked, if_true] using hBan z 1
  have hBannedY (z : Cut S level len start top) : array z 2 ∉ banY := by
    simpa only [blocked, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true] using hBan z 2
  have hBoth : Function.Injective fun t => site t 1 := by
    rintro (t | z) (u | v) he
    · exact congrArg Sum.inl (hNat he)
    · exact (hBannedX v (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, he⟩))).elim
    · exact (hBannedX z (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, he.symm⟩))).elim
    · exact congrArg Sum.inr (hArray he)
  have hSite (t : CohortTerminal S level len start top) : reindexSite e (site t) ∈ grid.cells ∧
      site t 1 ∉ banX ∧ site t 2 ∉ banY := by
    cases t with
    | inl t => exact hNative t
    | inr z =>
      exact ⟨hComp z (array z) (hArrayNest z), fun h => hBannedX z (Finset.mem_union_left _ h), hBannedY z⟩
  have hActive (u : CohortTerminal S level len start top) (hu : u ∈ active) : ∃ t, u = Sum.inl t := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hu
    exact ⟨t, ht.symm⟩
  have hActiveCard : active.card = slots.card := Finset.card_image_of_injective _ Sum.inl_injective
  obtain ⟨W, order, hRead, hIn, hDis, hAvoid, hLead⟩ := exists_transverseTwoSidedCombFamily_avoidingLeads
    e cohortRoutingAxes_zero cohortRoutingAxes_one cohortRoutingAxes_two n members site T hT grid
    (cohortCombMembers_card S level len start top) (fun _ t _ => (hSite t).1)
    (cohortCombMembers_pairwise S level len start top) hBoth I obstacle long width hShort active allRaw allSide rawWidth
    (fun u hu => by obtain ⟨t, rfl⟩ := hActive u hu; exact (hRaw t).1)
    (fun u hu => by obtain ⟨t, rfl⟩ := hActive u hu; exact (hRaw t).2)
    deckLo deckHi spineLo spineHi (by simpa only [hActiveCard, cuts, Finset.card_univ] using hDeck)
    hSpine hDeckGrid hSpineGrid (fun _ t _ => (hSite t).2.1) (fun _ t _ => (hSite t).2.2)
  exact ⟨array, W, order, hRead, hArrayBounds, hIn, hDis, hAvoid,
    fun z t => hLead z (.inl t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)⟩





end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Register room clearance independently of the endpoints of actual leads. -/
set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- Choose the interior decks, common spine, private array rooms and all actual
cohort combs. The input lead sites are the sites of the protected
selection and the obstacle list includes every frozen native room. -/
theorem exists_actualProtectedTwoSidedCohortComb_withRawRegistry_p2mProof_376abc092f37 {ι V ρ : Type} [Fintype V]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (mesh fat margin rawWidth stationaryWidth : ℕ)
    (hMesh : 0 < mesh)
    (raw registeredRaw : V → HalfOpenLatticeBox 3) (owner : Slot S level len start top → V)
    (old q : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (compartment : Cut S level len start top → HalfOpenLatticeBox 3)
    (O : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hRaw : ∀ v j, (raw v).upper j - (raw v).lower j ≤ (rawWidth : ℤ))
    (hRegistered : ∀ v j, (registeredRaw v).upper j - (registeredRaw v).lower j ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ O, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ))
    (hSame : ∀ i j, j ≠ (2 : Fin 3) → q i j = old i j)
    (hInj : Function.Injective fun i => q i 1)
    (hBan : ∀ i, old i 1 ∉ stationaryLeadBans O obstacle long mesh 1)
    (hRay : ∀ i, q i 2 ∉ blockedCohortMeshLabels Finset.univ registeredRaw mesh 2 ∧
      q i 2 ∉ blockedCohortMeshLabels (O.filter fun r => long r = 1) obstacle mesh 2)
    (hTang : ∀ i, (raw (owner i)).lower 0 ≤ (placedGridRoom mesh (q i)).lower 0 ∧
      (placedGridRoom mesh (q i)).upper 0 ≤ (raw (owner i)).upper 0) :
    let e := cohortRoutingAxes
    let I := (Finset.univ : Finset V).disjSum O
    let nSlots := Fintype.card (Slot S level len start top)
    let nCuts := Fintype.card (Cut S level len start top)
    let width := max rawWidth stationaryWidth
    let deck := nCuts + I.card * width + nSlots * rawWidth + (nSlots + nCuts)
    let spine := 1 + I.card * width + (nSlots + nCuts)
    let reserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
    let compliant (R : HalfOpenLatticeBox 3) :=
      ∀ j, B.lower j + (fat : ℤ) + gridPitch mesh ≤ R.lower j ∧
        R.upper j + (fat : ℤ) + gridPitch mesh ≤ B.upper j
    (∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
    (∀ i, compliant (placedGridRoom mesh (q i))) →
    (∀ z, compliant (compartment z)) →
    (∀ z j, 2 * (margin : ℤ) + ((nCuts : ℤ) + (I.card * width + nSlots : ℕ) + 3) * gridPitch mesh ≤
      (compartment z).upper j - (compartment z).lower j) →
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, (B.reindex e).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch mesh ∧
        grid.upper j * gridPitch mesh + (fat : ℤ) ≤ (B.reindex e).upper j) ∧
      ∃ array : Cut S level len start top → Site 3,
      let n (z : Cut S level len start top) := (groups S level len start top z).card
      let site : CohortTerminal S level len start top → Site 3 := Sum.elim q array
      let members := cohortCombMembers S level len start top
      ∃ (W : ∀ z, TwoSidedCohortComb (n z)) (order : ∀ z, Fin (n z + 1) ≃ ↥(members z)),
        (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite e (site (order z j).val)) ∧
        (∀ z j, (compartment z).lower j + (margin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
          (placedGridRoom mesh (array z)).upper j + (margin : ℤ) ≤ (compartment z).upper j) ∧
        (∀ z, ((W z).physical mesh hMesh).arena ⊆
          (stretchedLatticeBox (fun _ t => t * gridPitch mesh) grid).finsetCells) ∧
        (Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena) ∧
        (∀ z, Disjoint ((W z).physical mesh hMesh).arena (I.biUnion fun r =>
          ((Sum.elim registeredRaw obstacle r).reindex e).finsetCells)) ∧
        ∀ z t, Disjoint ((W z).physical mesh hMesh).arena
          ((nativeWideLeadTube (raw (owner t)) mesh (q t) (side t) false).reindex e).finsetCells := by
  classical
  intro e I nSlots nCuts width deck spine reserve compliant hAmbient hNative hComp hCompWidth
  let boxes := fun r => (Sum.elim registeredRaw obstacle r).reindex e
  let axis (r : V ⊕ ρ) := e.symm (nativeMixedObstacleAxis long r)
  let banX := blockedCohortMeshLabels (I.filter fun p => axis p ≠ 0) boxes mesh 0
  let banY := blockedCohortMeshLabels (I.filter fun p => axis p = 0) boxes mesh 1
  let slots := (Finset.univ : Finset (Slot S level len start top))
  let blocked (j : Fin 3) := if j = 1 then banX ∪ slots.image (fun t => q t 1) else if j = 2 then banY else ∅
  have hS (r : _) (hr : r ∈ I) (j : Fin 3) (hj : j ≠ axis r) :
      (boxes r).upper j - (boxes r).lower j ≤ (width : ℤ) :=
    nativeMixedRegistry_short_widths O registeredRaw obstacle long rawWidth stationaryWidth hRegistered hShort r hr j hj
  have hX : banX.card ≤ I.card * width := by
    apply (blockedCohortMeshLabels_card_le _ boxes mesh width 0 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hj⟩ := Finset.mem_filter.mp hr
    exact hS r hr 0 (Ne.symm hj)
  have hY : banY.card ≤ I.card * width := by
    apply (blockedCohortMeshLabels_card_le _ boxes mesh width 1 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hj⟩ := Finset.mem_filter.mp hr
    exact hS r hr 1 (by rw [hj]; decide)
  have hb (j : Fin 3) : (blocked j).card ≤ I.card * width + nSlots := by
    by_cases h₁ : j = 1
    · subst j
      simp only [blocked, if_true]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hX (by
        simpa only [slots, nSlots, Finset.card_univ] using Finset.card_image_le (f := fun t => q t 1) (s := slots)))
    · by_cases h₂ : j = 2
      · simp only [blocked, h₂, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
        exact hY.trans (Nat.le_add_right _ _)
      · simp [blocked, h₁, h₂]
  obtain ⟨grid, hGrid, hCap, onGrid⟩ := exists_twoSidedCombGrid (B.reindex e) mesh fat
    (reserve ∘ e) hMesh (fun j => hAmbient (e j))
  have hPlaced (p : Site 3) (h : compliant (placedGridRoom mesh p)) :
      reindexSite e p ∈ grid.cells :=
    onGrid (reindexSite e p) (fun j => h (e j))
  refine ⟨grid, hGrid, ?_⟩
  apply exists_actualTwoSidedCohortCombFamily_withArrayRooms S level len start top mesh margin hMesh grid q (raw ∘ owner)
    side compartment I boxes axis width rawWidth (grid.upper 2 - (deck : ℤ)) (grid.upper 2)
    (grid.upper 1 - (spine : ℤ)) (grid.upper 1) hInj
  · intro t
    exact ⟨hPlaced (q t) (hNative t), nativeLead_labels_avoid_mixed_registry O registeredRaw obstacle long mesh (old t) (q t)
      (hSame t 1 (by decide)) (hBan t) (hRay t).1 (hRay t).2⟩
  · exact fun t => ⟨hRaw (owner t) 0, hTang t⟩
  · exact hS
  · intro z j
    change 2 * (margin : ℤ) + ((nCuts : ℤ) + (blocked j).card + 3) * gridPitch mesh ≤ _
    have hcard : ((blocked j).card : ℤ) ≤ (I.card * width + nSlots : ℕ) := Int.ofNat_le.mpr (hb j)
    have hp : 0 ≤ gridPitch mesh := by simp [gridPitch]
    have hh : (nCuts : ℤ) + (blocked j).card + 3 ≤ (nCuts : ℤ) + (I.card * width + nSlots : ℕ) + 3 := by
      omega
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hp)).trans (hCompWidth z j)
  · intro z p hp
    apply hPlaced p
    intro j
    have h := hComp z j
    have hn := hp j
    exact ⟨h.1.trans hn.1, by omega⟩
  · simp only [deck, nCuts, nSlots, Fintype.card_sum, Cut, Slot, Finset.card_univ, Fintype.card_coe, Nat.cast_add, Nat.cast_mul]
    omega
  · simp only [spine, nCuts, nSlots, Fintype.card_sum, Cut, Slot, Fintype.card_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    omega
  · exact ⟨by simpa [e, reserve] using hCap 2, le_rfl⟩
  · exact ⟨by simpa [e, reserve] using hCap 1, le_rfl⟩



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_actualProtectedTwoSidedCohortComb_withRawRegistry_p2mProof_376abc092f37 := @ContinuousRectangleTilings.LiteralCohortTags.exists_actualProtectedTwoSidedCohortComb_withRawRegistry_p2mProof_376abc092f37
