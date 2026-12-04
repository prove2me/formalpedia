-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_countedFixedTrackCore
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:49:15.049197+00:00
-- url     : https://prove2.me/submissions/e4b375a5-e8f8-428d-b3c7-e4ea160cdccf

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_87.hex_01.Def_RectangleTilingsCountedTrackShoulders
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_72.hex_4d.Def_RectangleTilingsMarkedCutClusters
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ca.hex_ef.Def_RectangleTilingsTwoScaleCutCompression
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Theorems.hex_47.hex_53.Thm_ContinuousRectangleTilings_exists_uniform_outerCapAuxiliaryCover
import Theorems.hex_c6.hex_7e.Thm_ContinuousRectangleTilings_exists_twoScaleCutCompression

/-!
# The auxiliary palette for upper base bands

Every auxiliary bar has one original-period side. The other two sides
are picked independently from two coprime lengths. Its charge ideal is
the original-period rod ideal, and every coordinate projection is positive
on sufficiently large rectangles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators













































theorem auxiliaryBarPalette_zeroCharge_iff (M c d : ℕ+) (hcd : Nat.Coprime c d)
    (U : Finset (Site 3)) :
    finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 ↔
      finiteRegionCharge (ProjectedArray.periodPalette M) U = 0 := by
  simp only [finiteRegionCharge, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
    auxiliaryBarPalette_chargeIdeal M c d hcd]









open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages









end ContinuousRectangleTilings

end

/-! A bounded compressed chart including every actual rectangular hole cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)





theorem cohortChartCuts_box (v : V) : UsesCuts (cohortChartCuts B old H) (B v) := by
  intro j
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨v, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩

theorem cohortChartCuts_hole (v : V) {p : ι} (hp : p ∈ old v) : UsesCuts (cohortChartCuts B old H) (H v p) := by
  intro j
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨v, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)⟩

theorem cohortChartCuts_card_le {N oldCount : ℕ} (hN : Fintype.card V ≤ N)
    (hOld : ∀ t, (old t).card ≤ oldCount) (j : Fin 3) :
    (cohortChartCuts B old H j).card ≤ N * (2 + oldCount * 2) := by
  classical
  have hTwo (x y : ℤ) : ({x, y} : Finset ℤ).card ≤ 2 := Finset.card_insert_le _ _
  unfold cohortChartCuts
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _t : V, (2 + oldCount * 2) := by
      apply Finset.sum_le_sum
      intro t _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add (hTwo _ _)
      calc
        _ ≤ ∑ p ∈ old t, ({(H t p).lower j, (H t p).upper j} : Finset ℤ).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ old t, 2 := Finset.sum_le_sum (fun p _ => hTwo _ _)
        _ = (old t).card * 2 := by simp
        _ ≤ oldCount * 2 := Nat.mul_le_mul_right _ (hOld t)
    _ = Fintype.card V * (2 + oldCount * 2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hN

variable {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)







end





end ContinuousRectangleTilings

end

/-! A finite family of raw cuts splits at its marked adjacent gaps.
Every short raw interval stays within a single resulting cluster. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings

theorem latticeCut_span_le_card_of_adjacent (S : Finset ℤ) (f : ℤ → ℤ) (step : ℤ) (hStep : 0 ≤ step)
    (u v : ℤ) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (h : ∀ a b, AdjacentLatticeCuts S a b → u ≤ a → b ≤ v → f b - f a ≤ step) :
    f v - f u ≤ (S.card : ℤ) * step := by
  classical
  induction S using Finset.induction_on_max generalizing u v with
  | empty => exact (Finset.notMem_empty _ hu).elim
  | insert b S hlt ih =>
    have hb : b ∉ S := fun h => (lt_irrefl b) (hlt b h)
    have hCard : (↑(insert b S).card : ℤ) = (S.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one]
    have hOld {x y : ℤ} (hxy : AdjacentLatticeCuts S x y) : AdjacentLatticeCuts (insert b S) x y := by
      refine ⟨Finset.mem_insert_of_mem hxy.1, Finset.mem_insert_of_mem hxy.2.1, hxy.2.2.1, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inr (hlt _ hxy.2.1).le
      · exact hxy.2.2.2 t ht
    rcases Finset.mem_insert.mp hu with hu | hu <;> rcases Finset.mem_insert.mp hv with hv | hv
    · rw [hu, hv, sub_self]
      exact mul_nonneg (Int.natCast_nonneg _) hStep
    · exact (not_le_of_gt (hlt v hv) (hu ▸ huv)).elim
    · subst v
      let a := S.max' ⟨u, hu⟩
      have ha : a ∈ S := Finset.max'_mem S _
      have hUa : u ≤ a := Finset.le_max' _ _ hu
      have hab : a ≤ b := (hlt _ ha).le
      have hAdj : AdjacentLatticeCuts (insert b S) a b := by
        refine ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ _, hlt _ ha, ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Or.inr le_rfl
        · exact Or.inl (Finset.le_max' _ _ ht)
      have hA := ih u a hu ha hUa (fun x y hxy hx hy => h x y (hOld hxy) hx (hy.trans hab))
      have hB := h a b hAdj hUa le_rfl
      rw [hCard, add_mul, one_mul]
      omega
    · have h' := ih u v hu hv huv (fun x y hxy hx hy => h x y (hOld hxy) hx hy)
      rw [hCard, add_mul, one_mul]
      omega

theorem exists_marked_latticeCut_gap (S : Finset ℤ) (threshold : ℕ) (u v : ℤ)
    (hu : u ∈ S) (hv : v ∈ S) (hWide : ((S.card * threshold : ℕ) : ℤ) < v - u) :
    ∃ a b, AdjacentLatticeCuts S a b ∧ u ≤ a ∧ b ≤ v ∧ (threshold : ℤ) < b - a := by
  by_contra h
  have hWidth : (S.card : ℤ) * threshold < v - u := by exact_mod_cast hWide
  have huv : u ≤ v := by have := Int.natCast_nonneg (S.card * threshold); omega
  have hh := latticeCut_span_le_card_of_adjacent S id threshold (Int.natCast_nonneg _) u v hu hv huv
    (fun a b hAdj ha hb => le_of_not_gt (fun ht => h ⟨a, b, hAdj, ha, hb, ht⟩))
  change v - u ≤ _ at hh
  omega



theorem exists_markedCutCluster (S : Finset ℤ) (threshold : ℕ) (u v low high : ℤ)
    (hu : u ∈ S) (hv : v ∈ S) (hl : low ∈ S) (hh : high ∈ S)
    (hLow : ((S.card * threshold : ℕ) : ℤ) < u - low)
    (hHigh : ((S.card * threshold : ℕ) : ℤ) < high - v) :
    Nonempty (MarkedCutCluster S threshold u v) := by
  classical
  let left := S.filter fun b => b ≤ u ∧ ∃ a, AdjacentLatticeCuts S a b ∧ (threshold : ℤ) < b - a
  let right := S.filter fun a => v ≤ a ∧ ∃ b, AdjacentLatticeCuts S a b ∧ (threshold : ℤ) < b - a
  have hLeft : left.Nonempty := by
    obtain ⟨a, b, hAdj, _, hb, hmark⟩ := exists_marked_latticeCut_gap S threshold low u hl hu hLow
    exact ⟨b, Finset.mem_filter.mpr ⟨hAdj.2.1, hb, a, hAdj, hmark⟩⟩
  have hRight : right.Nonempty := by
    obtain ⟨a, b, hAdj, ha, _, hmark⟩ := exists_marked_latticeCut_gap S threshold v high hv hh hHigh
    exact ⟨a, Finset.mem_filter.mpr ⟨hAdj.1, ha, b, hAdj, hmark⟩⟩
  let lower := left.max' hLeft
  let upper := right.min' hRight
  obtain ⟨_, hLower, a, ha, hALarge⟩ := Finset.mem_filter.mp (Finset.max'_mem left hLeft)
  obtain ⟨_, hUpper, b, hb, hBLarge⟩ := Finset.mem_filter.mp (Finset.min'_mem right hRight)
  exact ⟨⟨a, lower, upper, b, ha, hb, hALarge, hBLarge, hLower, hUpper,
    fun a b hAdj hb hu => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hAdj.2.1, hu, a, hAdj, hb⟩),
    fun a b hAdj ha hv => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hAdj.1, hv, b, hAdj, ha⟩)⟩⟩

theorem MarkedCutCluster.compressed_width {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ}
    {u v : ℤ} (C : TwoScaleCutCompression S M small large threshold shoulder)
    (E : MarkedCutCluster S threshold u v) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) (hSize : v - u ≤ threshold) :
    C.compressed E.upper - C.compressed E.lower ≤ S.card * ((small : ℤ) + M) := by
  apply latticeCut_span_le_card_of_adjacent S C.compressed ((small : ℤ) + M) (by positivity)
    E.lower E.upper E.leftAdjacent.2.1 E.rightAdjacent.1 (E.lower_le.trans (huv.trans E.upper_le))
  intro a b hAdj ha hb
  apply C.small_gap a b hAdj
  by_contra hmark
  have hmark' := lt_of_not_ge hmark
  by_cases hy : b ≤ u
  · have h := E.lower_nearest a b hAdj hmark' hy
    have hlt := hAdj.2.2.1
    omega
  · have hua : u ≤ a := (hAdj.2.2.2 u hu).resolve_right (by omega)
    by_cases hx : v ≤ a
    · have h := E.upper_nearest a b hAdj hmark' hx
      have hlt := hAdj.2.2.1
      omega
    · have hbv : b ≤ v := (hAdj.2.2.2 v hv).resolve_left hx
      omega

end ContinuousRectangleTilings

end

/-! The compact shoulders have uniformly bounded widths. Their actual
images grow on both sides without moving a raw track cut. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoScaleCutCompression.le_compressed {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ}
    (C : TwoScaleCutCompression S M small large threshold shoulder) {u v : ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (h : u ≤ v) : C.compressed u ≤ C.compressed v := by
  have h' := (C.distances u hu v hv h).1
  have hSmall : (0 : ℤ) ≤ small := Int.natCast_nonneg _
  omega



theorem MarkedCutCluster.exists_countedTrackShoulder
    {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ} {u v : ℤ}
    (E : MarkedCutCluster S threshold u v) (C : TwoScaleCutCompression S M small large threshold shoulder)
    (padding : ℕ) (hPadding : 0 < padding) (hBig : padding + (M : ℕ) ≤ large)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) (hSize : v - u ≤ threshold) :
    Nonempty (CountedTrackShoulder C padding u v) := by
  let leftExtra := C.compressed u - C.compressed E.lower
  let rightExtra := C.compressed E.upper - C.compressed v
  let leftWidth := roundUpMultiple (M : ℕ) (leftExtra + (padding : ℤ))
  let rightWidth := roundUpMultiple (M : ℕ) (rightExtra + (padding : ℤ))
  let lower := C.compressed u - leftWidth
  let upper := C.compressed v + rightWidth
  obtain ⟨hLeft, hLeftMin, hLeftMax⟩ := roundUpMultiple_spec M.pos (leftExtra + (padding : ℤ))
  obtain ⟨hRight, hRightMin, hRightMax⟩ := roundUpMultiple_spec M.pos (rightExtra + (padding : ℤ))
  have hLow : (padding : ℤ) ≤ C.compressed E.lower - lower ∧ C.compressed E.lower - lower < (padding : ℤ) + M := by
    dsimp [lower, leftExtra, leftWidth] at hLeftMin hLeftMax ⊢
    omega
  have hHigh : (padding : ℤ) ≤ upper - C.compressed E.upper ∧ upper - C.compressed E.upper < (padding : ℤ) + M := by
    dsimp [upper, rightExtra, rightWidth] at hRightMin hRightMax ⊢
    omega
  obtain ⟨hGapL, _, hStretchL⟩ := C.large_gap _ _ E.leftAdjacent E.leftLarge
  obtain ⟨hGapR, hStretchR, _⟩ := C.large_gap _ _ E.rightAdjacent E.rightLarge
  have hPad : (0 : ℤ) < padding := Int.natCast_pos.mpr hPadding
  have hBig' : (padding : ℤ) + (M : ℤ) ≤ large := by exact_mod_cast hBig
  have hL₀ : C.compressed E.leftBefore < lower := by omega
  have hL₁ : lower < C.compressed E.lower := by omega
  have hR₀ : C.compressed E.upper < upper := by omega
  have hR₁ : upper < C.compressed E.rightAfter := by omega
  have hXL := hStretchL lower hL₀.le hL₁
  have hXR := hStretchR upper hR₀ hR₁.le
  have hInside := C.le_compressed E.leftAdjacent.2.1 E.rightAdjacent.1 (E.lower_le.trans (huv.trans E.upper_le))
  have hWidth := E.compressed_width C hu hv huv hSize
  have hLeftPhase : (M : ℤ) ∣ u - C.stretch lower := by
    have he := (C.phase (C.compressed u)).sub (C.phase lower)
    rw [C.recovers u hu] at he
    have hEq : C.compressed u - lower = leftWidth := by dsimp only [lower]; ring
    rw [hEq] at he
    exact Int.modEq_zero_iff_dvd.mp (he.trans (Int.modEq_zero_iff_dvd.mpr hLeft))
  have hRightPhase : (M : ℤ) ∣ C.stretch upper - v := by
    have he := (C.phase upper).sub (C.phase (C.compressed v))
    rw [C.recovers v hv] at he
    have hEq : upper - C.compressed v = rightWidth := by dsimp only [upper]; ring
    rw [hEq] at he
    exact Int.modEq_zero_iff_dvd.mp (he.trans (Int.modEq_zero_iff_dvd.mpr hRight))
  have hE₁ := E.lower_le
  have hE₂ := E.upper_le
  exact ⟨⟨E, lower, upper, hLow, hHigh, hL₀, hR₁, by omega, by omega, hLeftPhase, hRightPhase, by omega, by omega⟩⟩

theorem CountedTrackShoulder.separated
    {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder padding : ℕ}
    {u v u' v' : ℤ} {C : TwoScaleCutCompression S M small large threshold shoulder}
    (E : CountedTrackShoulder C padding u v) (F : CountedTrackShoulder C padding u' v')
    (hv : v ∈ S) (hu' : u' ∈ S) (hDistance : ((S.card * threshold : ℕ) : ℤ) < u' - v) :
    (large : ℤ) - 2 * ((padding : ℤ) + M) ≤ F.lower - E.upper := by
  obtain ⟨a, b, hAdj, hva, hbu, hLarge⟩ := exists_marked_latticeCut_gap S threshold v u' hv hu' hDistance
  have ha := E.cluster.upper_nearest a b hAdj hLarge hva
  have hb := F.cluster.lower_nearest a b hAdj hLarge hbu
  have ha' := C.le_compressed E.cluster.rightAdjacent.1 hAdj.1 ha
  have hb' := C.le_compressed hAdj.2.1 F.cluster.leftAdjacent.2.1 hb
  have hGap := (C.large_gap a b hAdj hLarge).1
  have hE := E.upperOffset.2
  have hF := F.lowerOffset.2
  omega

end ContinuousRectangleTilings

end

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings



theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction





end ContinuousRectangleTilings.SingleHoleContraction

end

/-! The original wall reserve survives enlargement in the interior. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover



end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.finiteRegionCharge_stretchRegion_exact_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (f : Fin 3 → ℤ → ℤ) (hMono : ∀ j, StrictMono (f j))
    (hPhase : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (U : Finset (Site 3)) :
    finiteRegionCharge P (stretchRegion f U) = finiteRegionCharge P U := by
  have hDis : (U : Set (Site 3)).PairwiseDisjoint (fun p => (wireGridBlock f p).finsetCells) := by
    intro p _ q _ hne
    exact Finset.disjoint_left.mpr fun x hp hq =>
      Set.disjoint_left.mp (wireGridBlock_cells_disjoint f hMono hne)
        (((wireGridBlock f p).mem_finsetCells_iff x).mp hp)
        (((wireGridBlock f q).mem_finsetCells_iff x).mp hq)
  have hUnit (p : Site 3) :
      finiteRegionCharge P (wireGridBlock f p).finsetCells = finiteRegionCharge P {p} := by
    let B : HalfOpenLatticeBox 3 := ⟨p, fun j => p j + 1⟩
    let C := wireGridBlock f p
    have hB (j : Fin 3) : B.lower j ≤ B.upper j := by change p j ≤ p j + 1; omega
    have hC (j : Fin 3) : C.lower j ≤ C.upper j := (hMono j).monotone (hB j)
    have hWidth (j : Fin 3) :
        Nat.ModEq (M : ℕ) (latticeBoxSideLengths C j) (latticeBoxSideLengths B j) := by
      apply Int.natCast_modEq_iff.mp
      change (↑((C.upper j - C.lower j).toNat) : ℤ) ≡
        (↑((B.upper j - B.lower j).toNat) : ℤ) [ZMOD (M : ℤ)]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hC j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hB j))]
      exact (hPhase j (p j + 1)).sub (hPhase j (p j))
    have h := hP.finiteRegionCharge_eq_of_box_modEq_three M hM C.lower B.lower
      (latticeBoxSideLengths C) (latticeBoxSideLengths B) (fun j => hPhase j (p j)) hWidth
    rw [runGeometryBox_sideLengths_eq C hC, runGeometryBox_sideLengths_eq B hB] at h
    have hS : B.finsetCells = {p} := by
      ext q
      rw [B.mem_finsetCells_iff, Finset.mem_singleton]
      refine ⟨fun h => funext fun j => ?_, fun h => h ▸ fun j => ⟨le_rfl, by change p j < p j + 1; omega⟩⟩
      obtain ⟨hL, hR⟩ := h j
      change p j ≤ q j at hL
      change q j < p j + 1 at hR
      omega
    rwa [← hS]
  change finiteRegionCharge P (U.biUnion (fun p => (wireGridBlock f p).finsetCells)) = _
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hDis]
  exact Finset.sum_congr rfl (fun p _ => by simpa [finiteRegionCharge] using hUnit p)

end ContinuousRectangleTilings

end

/-! A compact auxiliary core around fixed track footprints has a bound
chosen before the actual guard shoulders. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

theorem AuxiliaryBasePrimitiveCover.stretch_exact
    {M width limit : ℕ} {U : Finset (Site 3)} (A : AuxiliaryBasePrimitiveCover M width limit U) (hWidth : 0 < width)
    (g : Fin 3 → ℤ → ℤ) (hg : ∀ j, StrictMono (g j)) (hM : ∀ j u, g j u ≡ u [ZMOD (M : ℤ)]) :
    ∃ D : AuxiliaryBasePrimitiveCover M width limit (stretchRegion g U), D.count = A.count := by
  let B (p : Fin A.count) := stretchedLatticeBox g (A.box p)
  have hPos (p : Fin A.count) (j : Fin 3) : (A.box p).lower j < (A.box p).upper j := by
    by_cases h : j = A.normal p
    · subst j
      exact (A.geometry p).supportPositive
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hWidth).trans_le ((A.geometry p).transverseFat j h))
  have hPrim (p : Fin A.count) : AuxiliaryPeriodicPrimitive M width (B p) (A.normal p) := by
    let j := A.normal p
    refine ⟨hg j (hPos p j), ?_, fun j hj => ((A.geometry p).transverseFat j hj).trans
      (intervalLength_le_of_strictMono _ (hg j) (hPos p j).le)⟩
    have h := (hM j ((A.box p).upper j)).sub (hM j ((A.box p).lower j))
    exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (A.geometry p).supportPeriod))
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox g (A.box p)).finsetCells (stretchedLatticeBox g (A.box q)).finsetCells
    rw [← stretchRegion_box g hg, ← stretchRegion_box g hg]
    exact wireGridLiftCells_disjoint g hg (A.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion g U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion g (A.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => (stretchRegion_box g hg (A.box p)).symm
      _ = stretchRegion g (Finset.univ.biUnion fun p => (A.box p).finsetCells) := (stretchRegion_biUnion g _ _).symm
      _ = _ := congrArg (stretchRegion g) A.cover
  exact ⟨⟨A.count, A.count_le, B, A.normal, hPrim, hDisjoint, hCover⟩, rfl⟩

theorem exists_countedFixedTrackCore_p2mProof_b6d64f1420e4 (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hWidth : 0 < width) (hc : width ≤ c) (hd : width ≤ d) :
    ∀ countBound rawBound : ℕ, ∃ limit : ℕ,
    ∀ shoulder : ℕ, ∃ separation : ℕ,
    ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3),
    I.card ≤ countBound → (∀ j, (separation : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ I, (F p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (F p).upper j - (F p).lower j ≤ (rawBound : ℤ)) →
    (∀ p ∈ I, ∀ j, B.lower j + (separation : ℤ) ≤ (F p).lower j ∧
      (F p).upper j + (separation : ℤ) ≤ B.upper j) →
    ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (separation : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B) ∧
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) ∧
      (∀ p ∈ I, ∀ j,
        ((shoulder : ℤ) ≤ (F p).lower j - (E p).lower j ∧ (M : ℤ) ∣ (F p).lower j - (E p).lower j) ∧
        ((shoulder : ℤ) ≤ (E p).upper j - (F p).upper j ∧ (M : ℤ) ∣ (E p).upper j - (F p).upper j)) ∧
      let U := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      (finiteRegionCharge (periodPalette M) U = 0 → Nonempty (AuxiliaryBasePrimitiveCover M width limit U)) := by
  obtain ⟨minimum, hMinimum, solve⟩ := exists_uniform_outerCapAuxiliaryCover M c d hcd width hc hd
  let period : ℕ+ := ⟨(M : ℕ) * (c : ℕ) * (d : ℕ), Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos⟩
  have hMPeriod : (M : ℕ) ∣ (period : ℕ) := dvd_mul_right _ _ |>.trans (dvd_mul_right _ _)
  intro countBound rawBound
  let cutCount := 2 + countBound * 2
  let small := max 1 rawBound
  let padding := minimum
  let compactBound := cutCount * (small + (period : ℕ)) + 2 * (padding + (period : ℕ))
  obtain ⟨fat, margin, limit, _hFat, fill⟩ := solve countBound compactBound
  let large := max small (max fat (margin + 2 * (padding + (period : ℕ))))
  refine ⟨limit, ?_⟩
  intro shoulder
  let late := shoulder * (period : ℕ) + (period : ℕ)
  have hLate : shoulder ≤ late := (Nat.le_mul_of_pos_right _ period.pos).trans (Nat.le_add_right _ _)
  let threshold := large + (period : ℕ) + 2 * late
  let separation := cutCount * threshold + 1
  refine ⟨separation, ?_⟩
  intro ι B I F hCount hLarge hNest hBound hWall hSep
  let levels := cohortChartCuts (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F)
  have hLevelCount (j : Fin 3) : (levels j).card ≤ cutCount := by
    simpa only [levels, Fintype.card_unit, one_mul, cutCount] using
      cohortChartCuts_card_le (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F)
        (N := 1) (by simp) (fun _ => hCount) j
  have hBoxCuts (j : Fin 3) : B.lower j ∈ levels j ∧ B.upper j ∈ levels j :=
    cohortChartCuts_box (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F) () j
  have hTrackCuts (p : ↥I) (j : Fin 3) : (F p.val).lower j ∈ levels j ∧ (F p.val).upper j ∈ levels j :=
    cohortChartCuts_hole (fun _ : Unit => B) (fun _ : Unit => I) (fun _ : Unit => F) () p.property j
  have hSmall : 0 < small := Nat.zero_lt_one.trans_le (le_max_left _ _)
  let C (j : Fin 3) := Classical.choice (exists_twoScaleCutCompression (levels j) period small large threshold late hSmall
    (le_max_left _ _) le_rfl (dvd_add (dvd_mul_left _ _) (dvd_refl _)))
  let g (j : Fin 3) := (C j).stretch
  have hg (j : Fin 3) : StrictMono (g j) := (C j).mono
  have hPhase (j : Fin 3) (u : ℤ) : g j u ≡ u [ZMOD (M : ℤ)] :=
    ((C j).phase u).of_dvd (Int.natCast_dvd_natCast.mpr hMPeriod)
  let base : HalfOpenLatticeBox 3 := ⟨fun j => (C j).compressed (B.lower j), fun j => (C j).compressed (B.upper j)⟩
  have hLevelGap (j : Fin 3) : (((levels j).card * threshold : ℕ) : ℤ) < separation :=
    Int.ofNat_lt.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (hLevelCount j)))
  have hWidthCompact (j : Fin 3) : (fat : ℤ) ≤ base.upper j - base.lower j := by
    obtain ⟨a, b, hAdj, ha, hb, hmark⟩ := exists_marked_latticeCut_gap (levels j) threshold (B.lower j) (B.upper j)
      (hBoxCuts j).1 (hBoxCuts j).2 ((hLevelGap j).trans_le (hLarge j))
    have hGap := ((C j).large_gap _ _ hAdj hmark).1
    have hl := (C j).le_compressed (hBoxCuts j).1 hAdj.1 ha
    have hu := (C j).le_compressed hAdj.2.1 (hBoxCuts j).2 hb
    have hf : (fat : ℤ) ≤ large := Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
    change (fat : ℤ) ≤ (C j).compressed (B.upper j) - (C j).compressed (B.lower j)
    omega
  have hReady (p : ↥I) (j : Fin 3) : Nonempty (CountedTrackShoulder (C j) padding ((F p.val).lower j) ((F p.val).upper j)) := by
    have hRoom := hWall p.val p.property j
    have hLo : (((levels j).card * threshold : ℕ) : ℤ) < (F p.val).lower j - B.lower j := by
      have := hLevelGap j; omega
    have hHi : (((levels j).card * threshold : ℕ) : ℤ) < B.upper j - (F p.val).upper j := by
      have := hLevelGap j; omega
    obtain ⟨E⟩ := exists_markedCutCluster (levels j) threshold ((F p.val).lower j) ((F p.val).upper j) (B.lower j) (B.upper j)
      (hTrackCuts p j).1 (hTrackCuts p j).2 (hBoxCuts j).1 (hBoxCuts j).2 hLo hHi
    have hRawThreshold : rawBound ≤ threshold :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hPadBig : padding + (period : ℕ) ≤ large := by
      apply le_trans (b := margin + 2 * (padding + (period : ℕ))) (by omega)
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact E.exists_countedTrackShoulder (C j) padding hMinimum hPadBig (hTrackCuts p j).1 (hTrackCuts p j).2
      ((hNest p.val p.property j).2.1) ((hBound p.val p.property j).trans (Int.ofNat_le.mpr hRawThreshold))
  let enclosure (p : ↥I) (j : Fin 3) := Classical.choice (hReady p j)
  let compactCore (p : ι) : HalfOpenLatticeBox 3 := if hp : p ∈ I then
    ⟨fun j => (enclosure ⟨p, hp⟩ j).lower, fun j => (enclosure ⟨p, hp⟩ j).upper⟩ else base
  let E (p : ι) := stretchedLatticeBox g (compactCore p)
  have hRead (p : ι) (hp : p ∈ I) : compactCore p =
      ⟨fun j => (enclosure ⟨p, hp⟩ j).lower, fun j => (enclosure ⟨p, hp⟩ j).upper⟩ := by simp [compactCore, hp]
  have hAllCuts (j : Fin 3) (z : ℤ) (hz : z ∈ levels j) : B.lower j ≤ z ∧ z ≤ B.upper j := by
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp ht with ht | ht
    · have ht' : z = B.lower j ∨ z = B.upper j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
      have hh := hLarge j
      have hn := Int.natCast_nonneg separation
      rcases ht' with rfl | rfl <;> omega
    · obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp ht
      have ht' : z = (F p).lower j ∨ z = (F p).upper j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hp'
      have hh := hNest p hp j
      rcases ht' with rfl | rfl <;> omega
  have hCompactNest (p : ι) (hp : p ∈ I) : (compactCore p).IsNestedIn base := by
    intro j'
    rw [hRead p hp]
    let A := enclosure ⟨p, hp⟩ j'
    have hl := (C j').le_compressed (hBoxCuts j').1 A.cluster.leftAdjacent.1
      (hAllCuts j' _ A.cluster.leftAdjacent.1).1
    have hu := (C j').le_compressed A.cluster.rightAdjacent.2.1 (hBoxCuts j').2
      (hAllCuts j' _ A.cluster.rightAdjacent.2.1).2
    exact ⟨hl.trans A.lower_near.le, sub_nonneg.mp ((by positivity : 0 ≤ 2 * (padding : ℤ)).trans A.width.1), A.upper_near.le.trans hu⟩
  have hCompactSize (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (minimum : ℤ) ≤ (compactCore p).upper j - (compactCore p).lower j ∧
      (compactCore p).upper j - (compactCore p).lower j ≤ compactBound := by
    rw [hRead p hp]
    have hh := (enclosure ⟨p, hp⟩ j).width
    have hN : ((levels j).card : ℤ) ≤ cutCount := Int.ofNat_le.mpr (hLevelCount j)
    have hm := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (small : ℤ) + period)
    have hPad : (minimum : ℤ) ≤ 2 * (padding : ℤ) := by dsimp [padding]; omega
    exact ⟨hPad.trans hh.1, hh.2.trans (by push_cast [compactBound]; omega)⟩
  have hCompactClear (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (margin : ℤ) ≤ (compactCore p).lower j - base.lower j ∧
      (margin : ℤ) ≤ base.upper j - (compactCore p).upper j := by
    rw [hRead p hp]
    let G := enclosure ⟨p, hp⟩ j
    have hl := ((C j).large_gap _ _ G.cluster.leftAdjacent G.cluster.leftLarge).1
    have hr := ((C j).large_gap _ _ G.cluster.rightAdjacent G.cluster.rightLarge).1
    have hL := (C j).le_compressed (hBoxCuts j).1 G.cluster.leftAdjacent.1 (hAllCuts j _ G.cluster.leftAdjacent.1).1
    have hR := (C j).le_compressed G.cluster.rightAdjacent.2.1 (hBoxCuts j).2 (hAllCuts j _ G.cluster.rightAdjacent.2.1).2
    have hLarge : (margin : ℤ) + 2 * ((padding : ℤ) + period) ≤ large := by
      exact_mod_cast ((le_max_right fat (margin + 2 * (padding + (period : ℕ)))).trans (le_max_right small _))
    have hLow := G.lowerOffset.2
    have hHi := G.upperOffset.2
    change (margin : ℤ) ≤ G.lower - (C j).compressed (B.lower j) ∧
      (margin : ℤ) ≤ (C j).compressed (B.upper j) - G.upper
    omega
  have hCompactPair : (I : Set ι).Pairwise fun p q => (compactCore p).SeparatedBy (compactCore q) (margin : ℤ) := by
    intro p hp q hq hne
    have hm : (margin : ℤ) + 2 * ((padding : ℤ) + period) ≤ large := by
      exact_mod_cast ((le_max_right fat (margin + 2 * (padding + (period : ℕ)))).trans (le_max_right small _))
    obtain ⟨j, h | h⟩ := hSep hp hq hne
    · refine ⟨j, Or.inl ?_⟩
      change (F p).upper j + (separation : ℤ) ≤ (F q).lower j at h
      have hs' := hLevelGap j
      have hGap := (enclosure ⟨p, hp⟩ j).separated (enclosure ⟨q, hq⟩ j) (hTrackCuts ⟨p, hp⟩ j).2
        (hTrackCuts ⟨q, hq⟩ j).1 (by
          change (((levels j).card * threshold : ℕ) : ℤ) < (F q).lower j - (F p).upper j
          omega)
      rw [hRead p hp, hRead q hq]
      change (enclosure ⟨p, hp⟩ j).upper + (margin : ℤ) ≤ (enclosure ⟨q, hq⟩ j).lower
      omega
    · refine ⟨j, Or.inr ?_⟩
      change (F q).upper j + (separation : ℤ) ≤ (F p).lower j at h
      have hs' := hLevelGap j
      have hGap := (enclosure ⟨q, hq⟩ j).separated (enclosure ⟨p, hp⟩ j) (hTrackCuts ⟨q, hq⟩ j).2
        (hTrackCuts ⟨p, hp⟩ j).1 (by
          change (((levels j).card * threshold : ℕ) : ℤ) < (F p).lower j - (F q).upper j
          omega)
      rw [hRead p hp, hRead q hq]
      change (enclosure ⟨q, hq⟩ j).upper + (margin : ℤ) ≤ (enclosure ⟨p, hp⟩ j).lower
      omega
  have hBase : stretchedLatticeBox g base = B := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact (C j).recovers _ (hBoxCuts j).1
    · exact (C j).recovers _ (hBoxCuts j).2
  have hEnlarge (p : ι) (hp : p ∈ I) : ∀ j,
      ((shoulder : ℤ) ≤ (F p).lower j - (E p).lower j ∧ (M : ℤ) ∣ (F p).lower j - (E p).lower j) ∧
      ((shoulder : ℤ) ≤ (E p).upper j - (F p).upper j ∧ (M : ℤ) ∣ (E p).upper j - (F p).upper j) := by
    intro j
    let G := enclosure ⟨p, hp⟩ j
    have hMs : (M : ℤ) ∣ (period : ℤ) := Int.natCast_dvd_natCast.mpr hMPeriod
    dsimp only [E, stretchedLatticeBox]
    rw [hRead p hp]
    exact ⟨⟨(Int.ofNat_le.mpr hLate).trans G.lowerActual, hMs.trans G.lowerPeriod⟩,
      ⟨(Int.ofNat_le.mpr hLate).trans G.upperActual, hMs.trans G.upperPeriod⟩⟩
  have hRealNest (p : ι) (hp : p ∈ I) : (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B := by
    constructor
    · intro j
      obtain ⟨⟨hl, _⟩, hu, _⟩ := hEnlarge p hp j
      have hn : (0 : ℤ) ≤ shoulder := Int.natCast_nonneg _
      exact ⟨by omega, (hNest p hp j).2.1, by omega⟩
    · rw [← hBase]
      exact fun j => ⟨(hg j).monotone (hCompactNest p hp j).1,
        (hg j).monotone (hCompactNest p hp j).2.1, (hg j).monotone (hCompactNest p hp j).2.2⟩
  have hCompactDisj : (I : Set ι).PairwiseDisjoint fun p => (compactCore p).finsetCells :=
    fun _ hp _ hq hn => (hCompactPair hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
  have hRealDisj : (I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells := by
    intro p hp q hq hn
    change Disjoint (stretchedLatticeBox g (compactCore p)).finsetCells (stretchedLatticeBox g (compactCore q)).finsetCells
    rw [← stretchRegion_box g hg, ← stretchRegion_box g hg]
    exact wireGridLiftCells_disjoint g hg (hCompactDisj hp hq hn)
  refine ⟨E, hRealNest, hRealDisj, hEnlarge, ?_⟩
  intro U hZero
  let core := base.finsetCells \ I.biUnion (fun p => (compactCore p).finsetCells)
  have hU : stretchRegion g core = U := by
    rw [stretchRegion_sdiff g hg, stretchRegion_box g hg, hBase, stretchRegion_biUnion]
    congr 1
    apply Finset.biUnion_congr rfl
    intro p _
    exact stretchRegion_box g hg (compactCore p)
  have hCharge := (periodPalette_twoAxisCondition M).finiteRegionCharge_stretchRegion_exact_three M
    (periodPalette_side_dvd M) g hg hPhase core
  rw [hU, hZero] at hCharge
  obtain ⟨cover⟩ := fill base I compactCore hCount hWidthCompact hCompactNest hCompactSize
    (fun p hp j => ⟨Or.inr (hCompactClear p hp j).1, Or.inr (hCompactClear p hp j).2⟩) hCompactPair
    ((auxiliaryBarPalette_zeroCharge_iff M c d hcd core).mpr hCharge.symm)
  obtain ⟨live, _⟩ := cover.stretch_exact hWidth g hg hPhase
  exact ⟨live.castRegion hU⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_countedFixedTrackCore_p2mProof_b6d64f1420e4 := @ContinuousRectangleTilings.exists_countedFixedTrackCore_p2mProof_b6d64f1420e4
