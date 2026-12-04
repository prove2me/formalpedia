-- Prove2me | Definitions.hex_58.hex_aa.Def_RectangleTilingsFatFacePackets
-- name    : RectangleTilingsFatFacePackets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:21:59.595482+00:00
-- url     : https://prove2.me/theorems/58aa2b10-7eff-5a56-ac65-48b1243e19cf
-- title:
--   RectangleTilingsFatFacePackets

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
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
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators

/-! Positive three-dimensional packets on literal shared faces of cells. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem face_shift_mul_inverse (P : Finset (Box 3)) (j : Fin 3) (level : ℤ)
    (q : RectangleChargeRing P) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single j level)) *
      projectedAxisShift P j (-level) q = q := by
  rw [projectedAxisShift, ← faceChargeMonomial_axis, faceChargeMonomial,
    ← mul_assoc, ← map_mul, ← latticeMonomial_add]
  have hzero : (Pi.single j level : Site 3) + Pi.single j (-level) = 0 := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [hzero]
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (1 : LaurentRing 3) * q = q
  rw [map_one, one_mul]

private theorem faceSideCharge_region_sum {P : Finset (Box 3)} {m : ℕ}
    (B : Fin m → HalfOpenLatticeBox 3)
    (hd : Pairwise fun k l => Disjoint (B k).cells (B l).cells)
    (j : Fin 3) (s : Bool) :
    faceSideCharge P j s (Finset.univ.biUnion fun k => (B k).finsetCells) =
      ∑ k, faceSideCharge P j s (B k).finsetCells := by
  classical
  unfold faceSideCharge
  rw [Finset.filter_biUnion]
  unfold finiteRegionCharge
  apply Finset.sum_biUnion
  intro u _ v _ huv
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (hd huv)
    (((B u).mem_finsetCells_iff p).mp (Finset.mem_filter.mp hp).1)
    (((B v).mem_finsetCells_iff p).mp (Finset.mem_filter.mp hq).1)

/-- A packet fits a literal shared face with a uniform number of lanes.
The same charge alphabet works at every normal face level. -/
theorem TwoAxisCondition.exists_uniform_fatFacePacket {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ (axes : Fin 3 ≃ Fin 3) (q : RectangleChargeRing P), q ∈ W →
      ∀ (level : ℤ) (origin : Site 3) (gap : ℕ), ∃ m ≤ K, ∃ B : Fin m → HalfOpenLatticeBox 3,
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper j - (B k).lower j ∧
          (a : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k, level - ((a * M : ℕ) : ℤ) ≤ (B k).lower (axes 0) ∧
          (B k).lower (axes 0) ≤ level - (a : ℤ) ∧
          level + (a : ℤ) ≤ (B k).upper (axes 0) ∧
          (B k).upper (axes 0) ≤ level + ((a * M : ℕ) : ℤ) ∧
          (a : ℤ) ∣ level - (B k).lower (axes 0) ∧
          (a : ℤ) ∣ (B k).upper (axes 0) - level) ∧
        (∀ k j, j ≠ axes 0 →
          origin j + (k.val : ℤ) * ((a * M + M + gap : ℕ) : ℤ) ≤ (B k).lower j ∧
          (B k).upper j + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) *
            ((a * M + M + gap : ℕ) : ℤ)) ∧
        FiniteRegionTiling P (Finset.univ.biUnion fun k => (B k).finsetCells) ∧
        faceLevelCharge P (axes 0) level false (Finset.univ.biUnion fun k => (B k).finsetCells) = q ∧
        faceLevelCharge P (axes 0) level true (Finset.univ.biUnion fun k => (B k).finsetCells) = -q := by
  classical
  let F := faceAdjustedChargeCatalogue P M W
  let index := (Fin 3 ≃ Fin 3) × ↥F
  have hex (v : index) := hP.exists_separated_positive_face_grid_packet v.1 M a hMpos ha haM hM v.2.val
  choose n hn using hex
  let K : ℕ := Finset.univ.sup n
  refine ⟨K, fun axes q hq level origin gap => ?_⟩
  let c := projectedAxisShift P (axes 0) (-level) q
  let v : index := ⟨axes, ⟨c, hP.axisShift_mem_faceAdjustedCatalogue M hMpos hM W q hq _ _⟩⟩
  obtain ⟨tile, B₀, hd, hw, hnormal, hlane, htile, hqL, hqR, hgrid, hdepth⟩ := hn v origin gap
  let g : Site 3 := Pi.single (axes 0) level
  let B (k : Fin (n v)) := (B₀ k).translate g
  have hK : n v ≤ K := Finset.le_sup (f := n) (Finset.mem_univ v)
  have hd' : Pairwise (fun k l => Disjoint (B k).cells (B l).cells) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro u huk hul
    have hu : g + (u - g) = u := by abel
    rw [← hu] at huk hul
    exact Set.disjoint_left.mp (hd hkl) ((B₀ k).mem_translate_iff g _ |>.mp huk)
      ((B₀ l).mem_translate_iff g _ |>.mp hul)
  have he : (Finset.univ.biUnion fun k => (B k).finsetCells) =
      (Finset.univ.biUnion fun k => (B₀ k).finsetCells).image (fun u => g + u) := by
    simp only [B, HalfOpenLatticeBox.finsetCells_translate_image, Finset.biUnion_image]
  refine ⟨n v, hK, B, hd', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k j
    have hb := (hw k j).1
    have hw' : (B k).upper j - (B k).lower j = (B₀ k).upper j - (B₀ k).lower j := by
      change g j + (B₀ k).upper j - (g j + (B₀ k).lower j) = _
      omega
    rw [hw']
    exact ⟨hb, hgrid k j⟩
  · intro k
    have hn := hnormal k
    have hl : (B k).lower (axes 0) = level + (B₀ k).lower (axes 0) := by
      change g (axes 0) + (B₀ k).lower (axes 0) = _
      simp only [g, Pi.single_eq_same]
    have hu : (B k).upper (axes 0) = level + (B₀ k).upper (axes 0) := by
      change g (axes 0) + (B₀ k).upper (axes 0) = _
      simp only [g, Pi.single_eq_same]
    have hL : level - (level + (B₀ k).lower (axes 0)) = -(B₀ k).lower (axes 0) := by omega
    have hU : (level + (B₀ k).upper (axes 0)) - level = (B₀ k).upper (axes 0) := by omega
    rw [hl, hu, hL, hU]
    change -((a * M : ℕ) : ℤ) ≤ (B₀ k).lower (axes 0) ∧
      (B₀ k).lower (axes 0) ≤ -(a : ℤ) ∧
      (a : ℤ) ≤ (B₀ k).upper (axes 0) ∧
      (B₀ k).upper (axes 0) ≤ ((a * M : ℕ) : ℤ) at hn
    exact ⟨by omega, by omega, by omega, by omega, dvd_neg.mpr (hdepth k).1, (hdepth k).2⟩
  · intro k j hj
    simpa only [B, HalfOpenLatticeBox.translate, Pi.add_apply, g, Pi.single_eq_of_ne hj, zero_add,
      Nat.cast_add] using hlane k j hj
  · apply FiniteRegionTiling.biUnion
    · intro k _ l _ hkl
      exact Finset.disjoint_left.mpr fun u huk hul => Set.disjoint_left.mp (hd' hkl)
        (((B k).mem_finsetCells_iff u).mp huk) (((B l).mem_finsetCells_iff u).mp hul)
    · intro k _
      change FiniteRegionTiling P ((B₀ k).translate g).finsetCells
      rw [HalfOpenLatticeBox.finsetCells_translate_image]
      exact (htile k).translate_image g
  · rw [he, faceLevelCharge_translate, faceSideCharge_region_sum B₀ hd, hqL]
    exact face_shift_mul_inverse P (axes 0) level q
  · rw [he, faceLevelCharge_translate, faceSideCharge_region_sum B₀ hd, hqR]
    change (Ideal.Quotient.mk (rectangleChargeIdeal P)) (latticeMonomial (Pi.single (axes 0) level)) *
      -(projectedAxisShift P (axes 0) (-level) q) = -q
    apply Eq.trans (mul_neg
      (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (Pi.single (axes 0) level)))
      (projectedAxisShift P (axes 0) (-level) q))
    exact congrArg Neg.neg (face_shift_mul_inverse P (axes 0) level q)

/-- A rectangular packet frame sits across a literal shared face.
Its two halves belong to the two specified cells. -/
theorem fatFacePacket_frame_intersections (j : Fin 3) (level : ℤ)
    (lower upper frame : HalfOpenLatticeBox 3) (U : Finset (Site 3))
    (hL : lower.upper j = level) (hU : upper.lower j = level)
    (hDepthL : lower.lower j ≤ frame.lower j) (hDepthU : frame.upper j ≤ upper.upper j)
    (hWidth : ∀ k, k ≠ j →
      lower.lower k ≤ frame.lower k ∧ upper.lower k ≤ frame.lower k ∧
      frame.upper k ≤ lower.upper k ∧ frame.upper k ≤ upper.upper k)
    (hframe : U ⊆ frame.finsetCells) :
    lower.finsetCells ∩ U = U.filter (fun u => u j < level) ∧
    upper.finsetCells ∩ U = U.filter (fun u => level ≤ u j) ∧
    U ⊆ lower.finsetCells ∪ upper.finsetCells := by
  have hnLower (u : Site 3) (hu : u ∈ U) (hj : u j < level) :
      u ∈ lower.finsetCells := by
    apply (lower.mem_finsetCells_iff u).mpr
    have hf := (frame.mem_finsetCells_iff u).mp (hframe hu)
    intro k
    by_cases hk : k = j
    · subst k
      exact ⟨hDepthL.trans (hf j).1, hL ▸ hj⟩
    · obtain ⟨hl, _, hr, _⟩ := hWidth k hk
      exact ⟨hl.trans (hf k).1, (hf k).2.trans_le hr⟩
  have hnUpper (u : Site 3) (hu : u ∈ U) (hj : level ≤ u j) :
      u ∈ upper.finsetCells := by
    apply (upper.mem_finsetCells_iff u).mpr
    have hf := (frame.mem_finsetCells_iff u).mp (hframe hu)
    intro k
    by_cases hk : k = j
    · subst k
      exact ⟨hU ▸ hj, (hf j).2.trans_le hDepthU⟩
    · obtain ⟨_, hl, _, hr⟩ := hWidth k hk
      exact ⟨hl.trans (hf k).1, (hf k).2.trans_le hr⟩
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hc, h⟩ => ⟨h, hL ▸ ((lower.mem_finsetCells_iff u).mp hc j).2⟩,
      fun ⟨h, hj⟩ => ⟨hnLower u h hj, h⟩⟩
  · ext u
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hc, h⟩ => ⟨h, hU ▸ ((upper.mem_finsetCells_iff u).mp hc j).1⟩,
      fun ⟨h, hj⟩ => ⟨hnUpper u h hj, h⟩⟩
  · intro u hu
    obtain h | h := lt_or_ge (u j) level
    · exact Finset.mem_union_left _ (hnLower u hu h)
    · exact Finset.mem_union_right _ (hnUpper u hu h)

end ContinuousRectangleTilings


