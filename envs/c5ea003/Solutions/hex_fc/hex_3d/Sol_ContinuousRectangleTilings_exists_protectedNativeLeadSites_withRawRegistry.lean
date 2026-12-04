-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_protectedNativeLeadSites_withRawRegistry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:19:11.175044+00:00
-- url     : https://prove2.me/submissions/3a3faf4c-0794-484d-9ec3-c0f6cb35faff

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_34.hex_b6.Thm_ContinuousRectangleTilings_exists_nativeWideLeadRoomFamily_avoiding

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

/-! Literal transverse-coordinate exclusion for native leads and regular risers. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A finite forbidden label blocks the entire physical interval,
including negative lattice coordinates and the full outer room width. -/
theorem disjoint_of_meshCoordinate_not_blocked {ι : Type*} {S : Finset ι}
    (R : ι → HalfOpenLatticeBox 3) (T : ℕ) (j : Fin 3) (label : ℤ)
    {U : Set (Site 3)} (hLane : ∀ x ∈ U, x j / gridPitch T = label)
    (hLabel : label ∉ blockedCohortMeshLabels S R T j) (i : ι) (hi : i ∈ S) :
    Disjoint U (R i).cells := by
  apply Set.disjoint_left.mpr
  intro x hx hxR
  exact hLabel ((hLane x hx) ▸ mem_blockedCohortMeshLabels_of_interval hi (hxR j))

theorem nativeWideLeadTube_tangent_label (R : HalfOpenLatticeBox 3) (T : ℕ) (hT : 0 < T)
    (coarse : Site 3) (reflected : Bool) (j : Fin 3) (hj : j ≠ 2)
    (x : Site 3) (hx : x ∈ (nativeWideLeadTube R T coarse reflected false).cells) :
    x j / gridPitch T = coarse j := by
  apply gridRoom_interval_ediv T hT coarse j (x j)
  simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j









/-- Every full native lead and its regular room keep the same
prescribed lateral coordinate. Distinct late labels therefore protect
the whole pair, rather than just the room anchors. -/
theorem nativeWideLeadRoom_tangent_label (R : HalfOpenLatticeBox 3) (T : ℕ) (hT : 0 < T)
    (coarse : Site 3) (reflected : Bool) (j : Fin 3) (hj : j ≠ 2)
    (x : Site 3) (hx : x ∈ (placedGridRoom T coarse).cells ∪
      (nativeWideLeadTube R T coarse reflected false).cells) :
    x j / gridPitch T = coarse j :=
  hx.elim (fun h => gridRoom_interval_ediv T hT coarse j (x j) (h j))
    (nativeWideLeadTube_tangent_label R T hT coarse reflected j hj x)





end ContinuousRectangleTilings

end

/-! Actual bounded normal neighborhoods for the two-step lead placement. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem nativeWideLeadGuard_bounds (R : HalfOpenLatticeBox 3) (reflected : Bool) (reach : ℕ) (j : Fin 3) :
    let G := nativeWideLeadGuard R reflected reach
    R.lower j - (reach : ℤ) ≤ G.lower j ∧ G.lower j ≤ R.lower j ∧
      R.upper j ≤ G.upper j ∧ G.upper j ≤ R.upper j + (reach : ℤ) := by
  intro G
  have h := Int.natCast_nonneg reach
  by_cases hj : j = 2
  · subst j
    cases reflected <;> simp [G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab]
  · simp [G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

theorem nativeWideLeadGuard_nested (R B : HalfOpenLatticeBox 3) (reflected : Bool) (reach : ℕ)
    (hRB : R.IsNestedIn B)
    (hRoom : if reflected then (reach : ℤ) ≤ R.lower 2 - B.lower 2 else (reach : ℤ) ≤ B.upper 2 - R.upper 2) :
    (nativeWideLeadGuard R reflected reach).IsNestedIn B := by
  intro j
  have h := hRB j
  have hp := Int.natCast_nonneg reach
  by_cases hj : j = 2
  · subst j
    cases reflected <;> simp [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab] at hRoom ⊢ <;> omega
  · simpa [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

/-- The lead uses a literal guard computed before any new label is
selected. Physical allowance on the selected side and the common
finite exclusion count suffice for every allocated room and tube. -/
theorem exists_nativeWideLeadRoomFamily_in_ambient {I : Type} [Fintype I]
    (B : HalfOpenLatticeBox 3) (R : I → HalfOpenLatticeBox 3) (T minimum : ℕ)
    (old : I → Site 3) (reflected : I → Bool) (used : Finset ℤ)
    (hT : 0 < T) (hNest : ∀ i, (R i).IsNestedIn B)
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) →
      (R i).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (R i).upper j) :
    let reach := minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T
    let guard (i : I) := nativeWideLeadGuard (R i) (reflected i) reach
    (∀ i, if reflected i then (reach : ℤ) ≤ (R i).lower 2 - B.lower 2
      else (reach : ℤ) ≤ B.upper 2 - (R i).upper 2) →
    (∀ i, (guard i).IsNestedIn B) ∧
    ∃ q : I → Site 3, Function.Injective (fun i => q i 2) ∧ ∀ i,
      q i 2 ∉ used ∧
      (∀ j ≠ (2 : Fin 3), q i j = old i j) ∧
      (placedGridRoom T (q i)).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T (q i) (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T (q i) (reflected i)).2 -
        (nativeWideLeadEnds (R i) T (q i) (reflected i)).1 := by
  intro reach guard hDepth
  refine ⟨fun i => nativeWideLeadGuard_nested (R i) B (reflected i) reach (hNest i) (hDepth i), ?_⟩
  apply exists_nativeWideLeadRoomFamily_avoiding guard R T minimum old reflected used hT
  · intro i j
    have h := nativeWideLeadGuard_bounds (R i) (reflected i) reach j
    exact ⟨h.2.1, (hNest i j).2.1, h.2.2.1⟩
  · intro i j hj
    simpa [guard, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hTangent i j hj
  · intro i
    change (if reflected i then (reach : ℤ) ≤ (R i).lower 2 - (guard i).lower 2
      else (reach : ℤ) ≤ (guard i).upper 2 - (R i).upper 2)
    cases hs : reflected i <;> simp [guard, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, hs]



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

/-- Two distinct lateral labels separate the complete physical
native leads by a full mesh width, independently of lead lengths. -/
theorem nativeWideLeadTube_separated_of_distinct_label
    (R S : HalfOpenLatticeBox 3) (T : ℕ) (p q : Site 3) (side side' : Bool)
    (j : Fin 3) (hj : j ≠ 2) (h : p j ≠ q j) :
    (nativeWideLeadTube R T p side false).SeparatedBy (nativeWideLeadTube S T q side' false) (T : ℤ) := by
  refine ⟨j, ?_⟩
  simp only [nativeWideLeadTube, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (placedGridRoom_axisGap_of_lt p q j h)
  · exact Or.inr (placedGridRoom_axisGap_of_lt q p j h)



end ContinuousRectangleTilings

end

/-! Preserve the lead geometry while allowing clearance registers larger than each endpoint box. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Finish the lead placement after all the raw guards are frozen.
The late normal search excludes the separately registered old-two intervals and
the corresponding short intervals of the stationary rods. It keeps
the early wide tangent labels and the entire physical lead. -/
theorem exists_protectedNativeLeadSites_withRawRegistry_p2mProof_6a4c4cad822c {V I ρ : Type} [Fintype V] [Fintype I]
    (B : HalfOpenLatticeBox 3) (raw registeredRaw : V → HalfOpenLatticeBox 3) (owner : I → V)
    (T minimum rawWidth stationaryWidth : ℕ) (old : I → Site 3) (side : I → Bool)
    (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hT : 0 < T) (hNest : ∀ v, (raw v).IsNestedIn B)
    (hWidth : ∀ v, (registeredRaw v).upper 2 - (registeredRaw v).lower 2 ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (R r).upper j - (R r).lower j ≤ (stationaryWidth : ℤ))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) → (raw (owner i)).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (raw (owner i)).upper j)
    (hBan : ∀ i j, j ≠ (2 : Fin 3) → old i j ∉ stationaryLeadBans S R long T j)
    (hOld : Function.Injective fun i => old i 1) :
    let rayBudget := minimum + ((Fintype.card V * rawWidth + S.card * stationaryWidth) + Fintype.card I + 1) *
      (4 * T) + 3 * T
    (∀ i, if side i then (rayBudget : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2
      else (rayBudget : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2) →
    ∃ q : I → Site 3,
      (Function.Injective fun i => q i 1) ∧ (Function.Injective fun i => q i 2) ∧
      (∀ i j, j ≠ (2 : Fin 3) → q i j = old i j) ∧
      (∀ i, q i 2 ∉ blockedCohortMeshLabels (Finset.univ : Finset V) registeredRaw T 2 ∧
        q i 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) R T 2) ∧
      let outer (i : I) := nativeWideLeadTube (raw (owner i)) T (q i) (side i) false
      (∀ i, (placedGridRoom T (q i)).IsNestedIn B ∧ (outer i).IsNestedIn B ∧
        (minimum : ℤ) ≤ (outer i).upper 2 - (outer i).lower 2) ∧
      (∀ i, let G := nativeWideLeadGuard (raw (owner i)) (side i) rayBudget
        (placedGridRoom T (q i)).IsNestedIn G ∧ (outer i).IsNestedIn G) ∧
      (∀ i r, r ∈ S → Disjoint ((placedGridRoom T (q i)).cells ∪ (outer i).cells) (R r).cells) ∧
      Pairwise fun i k => (outer i).SeparatedBy (outer k) (T : ℤ) := by
  classical
  intro rayBudget hDepth
  let rawBan := blockedCohortMeshLabels (Finset.univ : Finset V) registeredRaw T 2
  let S' := S.filter fun r => long r = 1
  let rodBan := blockedCohortMeshLabels S' R T 2
  let used := rawBan ∪ rodBan
  have hRaw : rawBan.card ≤ Fintype.card V * rawWidth := by
    simpa only [Finset.card_univ] using blockedCohortMeshLabels_card_le (Finset.univ : Finset V) registeredRaw T rawWidth 2
      (fun v _ => hWidth v)
  have hRod : rodBan.card ≤ S.card * stationaryWidth := by
    apply (blockedCohortMeshLabels_card_le S' R T stationaryWidth 2 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
    exact hShort r hr 2 (by rw [hl]; decide)
  have hCount : used.card ≤ Fintype.card V * rawWidth + S.card * stationaryWidth :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hRaw hRod)
  have hReach : minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T ≤ rayBudget :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
  have hGrow (i : I) :
      let reach := minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T
      if side i then (reach : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2 else
        (reach : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2 := by
    have h := hDepth i
    cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
      exact (Int.ofNat_le.mpr hReach).trans h
  obtain ⟨hGuard, q, hZ, hEach⟩ := exists_nativeWideLeadRoomFamily_in_ambient B (raw ∘ owner)
    T minimum old side used hT (fun i => hNest (owner i)) hTangent hGrow
  have hSame (i : I) (j : Fin 3) (hj : j ≠ 2) : q i j = old i j := (hEach i).2.1 j hj
  have hX : Function.Injective fun i => q i 1 := by
    intro i k h
    change q i 1 = q k 1 at h
    rw [hSame i 1 (by decide), hSame k 1 (by decide)] at h
    exact hOld h
  refine ⟨q, hX, hZ, hSame, fun i => ⟨fun h => (hEach i).1 (Finset.mem_union_left _ h),
    fun h => (hEach i).1 (Finset.mem_union_right _ h)⟩, ?_⟩
  intro outer
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hh := hEach i
    have step : ∀ W : HalfOpenLatticeBox 3,
        W.IsNestedIn (nativeWideLeadGuard (raw (owner i)) (side i)
          (minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T)) → W.IsNestedIn B := by
      intro W hW j
      exact ⟨(hGuard i j).1.trans (hW j).1, (hW j).2.1, (hW j).2.2.trans (hGuard i j).2.2⟩
    exact ⟨step _ hh.2.2.1, step _ hh.2.2.2.1,
      by simpa only [outer, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_self] using hh.2.2.2.2⟩
  · intro i G
    let reach := minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T
    let localGuard := nativeWideLeadGuard (raw (owner i)) (side i) reach
    have hLocal : localGuard.IsNestedIn G := by
      intro j
      have h := Int.ofNat_le.mpr hReach
      have hj' := (hGuard i j).2.1
      change localGuard.lower j ≤ localGuard.upper j at hj'
      refine ⟨?_, hj', ?_⟩
      all_goals
        by_cases hj : j = 2
        · subst j
          cases hs : side i <;> simp [localGuard, G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, hs]
          all_goals omega
        · simp [localGuard, G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    have nested {W : HalfOpenLatticeBox 3} (hW : W.IsNestedIn localGuard) : W.IsNestedIn G :=
      fun j => ⟨(hLocal j).1.trans (hW j).1, (hW j).2.1, (hW j).2.2.trans (hLocal j).2.2⟩
    exact ⟨nested (hEach i).2.2.1, nested (hEach i).2.2.2.1⟩
  · intro i r hr
    by_cases hl : long r = 1
    · apply disjoint_of_meshCoordinate_not_blocked (S := S.filter fun p => long p = 1) R T 0 (q i 0)
        (nativeWideLeadRoom_tangent_label (raw (owner i)) T hT (q i) (side i) 0 (by decide)) _ r
        (Finset.mem_filter.mpr ⟨hr, hl⟩)
      simpa only [hSame i 0 (by decide), stationaryLeadBans, if_true] using hBan i 0 (by decide)
    · apply disjoint_of_meshCoordinate_not_blocked (S := S.filter fun p => long p ≠ 1) R T 1 (q i 1)
        (nativeWideLeadRoom_tangent_label (raw (owner i)) T hT (q i) (side i) 1 (by decide)) _ r
        (Finset.mem_filter.mpr ⟨hr, hl⟩)
      simpa only [hSame i 1 (by decide), stationaryLeadBans, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
        using hBan i 1 (by decide)
  · intro i k hne
    exact nativeWideLeadTube_separated_of_distinct_label (raw (owner i)) (raw (owner k)) T (q i) (q k)
      (side i) (side k) 1 (by decide) (fun h => hne (hX h))





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_protectedNativeLeadSites_withRawRegistry_p2mProof_6a4c4cad822c := @ContinuousRectangleTilings.exists_protectedNativeLeadSites_withRawRegistry_p2mProof_6a4c4cad822c
