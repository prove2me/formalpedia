-- Prove2me | Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges
-- name    : RectangleTilingsPositiveFaceCharges
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:40:13.121502+00:00
-- url     : https://prove2.me/theorems/83fa0315-7a74-567e-8398-65550fc51505
-- title:
--   RectangleTilingsPositiveFaceCharges

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator

/-!
# Positive three-dimensional charge packets at a single face

The sum of a full period of transverse translates is zero in the
three-dimensional quotient. Thus the negative of a face generator is
the sum of its remaining phase translates. The resulting packet can use
only positive original-grid carriers at the specified cut.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem faceFragmentCharge_translate_axis (P : Finset (Box 3))
    (axes : Fin 3 ≃ Fin 3) (R : ↥P) (v : Site 3) (n : ℕ) (j : Fin 3) (k : ℕ) :
    faceFragmentCharge P axes R (v + Pi.single j (k : ℤ)) n =
      (chargeCoordinate P j : RectangleChargeRing P) ^ k * faceFragmentCharge P axes R v n := by
  unfold faceFragmentCharge
  rw [faceChargeMonomial_add, faceChargeMonomial_axis, zpow_natCast, Units.val_pow_eq_pow_val]
  ring

/-- All phase translates of a face generator along one axis have total
charge zero. For a transverse axis they are all generators at the same cut. -/
theorem TwoAxisCondition.faceFragmentCharge_sum_transverse_phases_eq_zero {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (axes : Fin 3 ≃ Fin 3) (R : ↥P) (v : Site 3) (n : ℕ) (j : Fin 3) :
    (∑ k ∈ Finset.range M, faceFragmentCharge P axes R (v + Pi.single j (k : ℤ)) n) = 0 := by
  simp_rw [faceFragmentCharge_translate_axis]
  rw [← Finset.sum_mul, ← geometricFactor, hP.singleAxisCharge_eq_zero j M hM, zero_mul]

/-- The other tangential phases provide the positive inverse of the
phase-zero term. -/
theorem TwoAxisCondition.neg_faceFragmentCharge_eq_phase_sum {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (axes : Fin 3 ≃ Fin 3) (R : ↥P) (v : Site 3) (n : ℕ) (j : Fin 3) :
    -faceFragmentCharge P axes R v n =
      ∑ k ∈ (Finset.range M).erase 0, faceFragmentCharge P axes R (v + Pi.single j (k : ℤ)) n := by
  have hz := hP.faceFragmentCharge_sum_transverse_phases_eq_zero M hM axes R v n j
  have h := Finset.sum_erase_add (Finset.range M)
    (fun k : ℕ => faceFragmentCharge P axes R (v + Pi.single j (k : ℤ)) n)
    (Finset.mem_range.mpr hMpos : 0 ∈ Finset.range M)
  simp only [Nat.cast_zero, Pi.single_zero, add_zero, hz] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

set_option maxHeartbeats 800000 in
/-- The fixed finite catalogue generates the whole projected charge group
with nonnegative coefficients. -/
theorem TwoAxisCondition.exists_positive_faceCharge_combination {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (c : RectangleChargeRing P) :
    ∃ coeff : FaceChargeCatalogueIndex P axes M → ℕ,
      (∑ a, coeff a • faceCatalogueCharge P axes M a) = c := by
  classical
  let ι := FaceChargeCatalogueIndex P axes M
  let value : ι → RectangleChargeRing P := faceCatalogueCharge P axes M
  let S : AddSubmonoid (RectangleChargeRing P) := {
    carrier := {x | ∃ coeff : ι → ℕ, (∑ a, coeff a • value a) = x}
    zero_mem' := ⟨fun _ => 0, by simp⟩
    add_mem' := by
      rintro x y ⟨cx, hx⟩ ⟨cy, hy⟩
      refine ⟨fun a => cx a + cy a, ?_⟩
      simp only [add_nsmul, Finset.sum_add_distrib, hx, hy] }
  have hval (a : ι) : value a ∈ S := by
    refine ⟨fun b => if b = a then 1 else 0, ?_⟩
    simp only [ite_smul, one_nsmul, zero_nsmul]
    exact (Finset.sum_ite_eq' Finset.univ a value).trans (if_pos (Finset.mem_univ a))
  have hgen : fixedFaceChargeGenerators P axes ⊆ S := by
    rw [hP.fixedFaceChargeGenerators_eq_range_catalogue axes M hMpos hM]
    rintro _ ⟨a, rfl⟩
    exact hval a
  let G : AddSubgroup (RectangleChargeRing P) := {
    carrier := {x | x ∈ S ∧ -x ∈ S}
    zero_mem' := ⟨S.zero_mem, by simpa only [neg_zero] using S.zero_mem⟩
    add_mem' := by
      rintro x y ⟨hx, hnx⟩ ⟨hy, hny⟩
      exact ⟨S.add_mem hx hy, by simpa only [neg_add] using S.add_mem hnx hny⟩
    neg_mem' := by
      rintro x ⟨hx, hnx⟩
      exact ⟨hnx, by simpa only [neg_neg] using hx⟩ }
  have hle : fixedFaceChargeGroup P axes ≤ G := by
    apply (AddSubgroup.closure_le G).mpr
    rintro _ ⟨R, v, hv, n, hn, rfl⟩
    have hj : axes 1 ≠ axes 0 := axes.injective.ne (by decide)
    refine ⟨hgen ⟨R, v, hv, n, hn, rfl⟩, ?_⟩
    rw [hP.neg_faceFragmentCharge_eq_phase_sum M hMpos hM axes R v n (axes 1)]
    apply S.sum_mem
    intro k _
    let w : Site 3 := v + Pi.single (axes 1) (k : ℤ)
    have hw : w (axes 0) = 0 := by
      change v (axes 0) + (Pi.single (axes 1) (k : ℤ) : Site 3) (axes 0) = 0
      rw [hv, Pi.single_eq_of_ne hj.symm, zero_add]
    have hm : faceFragmentCharge P axes R w n ∈ fixedFaceChargeGenerators P axes :=
      ⟨R, w, hw, n, hn, rfl⟩
    exact hgen hm
  exact (hle (hP.mem_fixedFaceChargeGroup axes c)).1

set_option maxHeartbeats 1000000 in
/-- Expand the nonnegative coefficients into individual packets, omitting
the two zero-charge endpoint depths. -/
theorem TwoAxisCondition.exists_strict_faceCharge_list {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (c : RectangleChargeRing P) :
    ∃ (m : ℕ) (f : Fin m → FaceChargeCatalogueIndex P axes M),
      (∀ k, 0 < (f k).2.2.val ∧ (f k).2.2.val < ((f k).1.val (axes 0) : ℕ)) ∧
      (∑ k, faceCatalogueCharge P axes M (f k)) = c := by
  classical
  let ι := FaceChargeCatalogueIndex P axes M
  obtain ⟨coeff, hc⟩ := hP.exists_positive_faceCharge_combination axes M hMpos hM c
  let good (a : ι) : Prop := 0 < a.2.2.val ∧ a.2.2.val < (a.1.val (axes 0) : ℕ)
  let coeff' (a : ι) : ℕ := if good a then coeff a else 0
  have hcoeff (a : ι) : coeff' a • faceCatalogueCharge P axes M a =
      coeff a • faceCatalogueCharge P axes M a := by
    by_cases hg : good a
    · simp only [coeff', if_pos hg]
    · have hbound := a.2.2.isLt
      have he : a.2.2.val = 0 ∨ a.2.2.val = (a.1.val (axes 0) : ℕ) := by
        dsimp only [good] at hg
        omega
      have hzero : faceCatalogueCharge P axes M a = 0 := by
        rcases he with hn | hn
        · simp only [faceCatalogueCharge, hn, faceFragmentCharge_zero]
        · simp only [faceCatalogueCharge, hn, faceFragmentCharge_full]
      rw [hzero, nsmul_zero, nsmul_zero]
  let J := Σ a : ι, Fin (coeff' a)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun k => (e k).1, ?_, ?_⟩
  · intro k
    change good (e k).1
    have h : 0 < coeff' (e k).1 := Nat.zero_lt_of_lt (e k).2.isLt
    by_contra hbad
    simp [coeff', hbad] at h
  · calc
      _ = ∑ a : J, faceCatalogueCharge P axes M a.1 :=
        Equiv.sum_comp e (fun a : J => faceCatalogueCharge P axes M a.1)
      _ = ∑ a : ι, coeff' a • faceCatalogueCharge P axes M a := by
        simp [J, Fintype.sum_sigma]
      _ = c := by simpa only [hcoeff] using hc

/-- The charge assigned to one side of a fixed coordinate face. The
positive side includes the face itself. -/
noncomputable def faceSideCharge {d : ℕ} (P : Finset (Box d)) (i : Fin d) (positive : Bool)
    (U : Finset (Site d)) : RectangleChargeRing P := by
  classical
  exact finiteRegionCharge P (U.filter (fun u => if positive then 0 ≤ u i else u i < 0))

theorem faceSideCharge_add {d : ℕ} (P : Finset (Box d)) (i : Fin d) (U : Finset (Site d)) :
    faceSideCharge P i false U + faceSideCharge P i true U = finiteRegionCharge P U := by
  classical
  let L := U.filter (fun u => u i < 0)
  let H := U.filter (fun u => 0 ≤ u i)
  have hD : Disjoint L H := Finset.disjoint_left.mpr fun u hl hh =>
    (not_lt_of_ge (Finset.mem_filter.mp hh).2) (Finset.mem_filter.mp hl).2
  have he : L ∪ H = U := by
    ext u
    simp only [L, H, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hu
      by_cases hn : u i < 0
      · exact Or.inl ⟨hu, hn⟩
      · exact Or.inr ⟨hu, le_of_not_gt hn⟩
  change finiteRegionCharge P L + finiteRegionCharge P H = _
  rw [← finiteRegionCharge_union P L H hD, he]

/-- A single grid carrier thickened by a scale congruent to one modulo the
common period. The transverse anchor can be chosen in any matching phase. -/
def faceGridCarrier (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (w : Site 3) (n a : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox (w + Pi.single (axes 0) (-((a * n : ℕ) : ℤ)))
    (fun i => a * (R.val i : ℕ))

theorem faceGridCarrier_transverse_lower (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (w : Site 3) (n a : ℕ) (j : Fin 3) (hj : j ≠ axes 0) :
    (faceGridCarrier P axes R w n a).lower j = w j := by
  simp [faceGridCarrier, runGeometryBox, Pi.single_eq_of_ne hj]

theorem faceGridCarrier_width (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (w : Site 3) (n a : ℕ) (j : Fin 3) :
    (faceGridCarrier P axes R w n a).upper j - (faceGridCarrier P axes R w n a).lower j =
      ((a * (R.val j : ℕ) : ℕ) : ℤ) := by
  simp [faceGridCarrier, runGeometryBox]

theorem faceGridCarrier_normal_bounds (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (w : Site 3) (hw : w (axes 0) = 0) (n a : ℕ) (hn : n ≤ (R.val (axes 0) : ℕ)) :
    (faceGridCarrier P axes R w n a).lower (axes 0) = -((a * n : ℕ) : ℤ) ∧
      (faceGridCarrier P axes R w n a).upper (axes 0) =
        ((a * ((R.val (axes 0) : ℕ) - n) : ℕ) : ℤ) := by
  have hab : a * n ≤ a * (R.val (axes 0) : ℕ) := Nat.mul_le_mul_left _ hn
  have he : a * ((R.val (axes 0) : ℕ) - n) = a * (R.val (axes 0) : ℕ) - a * n := Nat.mul_sub _ _ _
  have he' : ((a * ((R.val (axes 0) : ℕ) - n) : ℕ) : ℤ) =
      ((a * (R.val (axes 0) : ℕ) : ℕ) : ℤ) - ((a * n : ℕ) : ℤ) := by
    rw [he, Nat.cast_sub hab]
  have hl : (faceGridCarrier P axes R w n a).lower (axes 0) = -((a * n : ℕ) : ℤ) := by
    simp [faceGridCarrier, runGeometryBox, hw]
  refine ⟨hl, ?_⟩
  change (faceGridCarrier P axes R w n a).lower (axes 0) +
    ((a * (R.val (axes 0) : ℕ) : ℕ) : ℤ) = _
  rw [hl, he']
  ring

theorem faceGridCarrier_positive_tiling (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (w : Site 3) (n a : ℕ) :
    FiniteRegionTiling P (faceGridCarrier P axes R w n a).finsetCells := by
  have hw (i : Fin 3) := faceGridCarrier_width P axes R w n a i
  obtain ⟨T, _, hdisj, he⟩ := exists_multipleGridTiling (faceGridCarrier P axes R w n a) R
    (fun i => sub_nonneg.mp (hw i ▸ Int.natCast_nonneg (a * (R.val i : ℕ))))
    (fun i => by rw [hw]; exact_mod_cast dvd_mul_left (R.val i : ℕ) a)
  exact ⟨T, hdisj, he⟩

private theorem faceGridCarrier_negative_cells (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (w : Site 3) (hw : w (axes 0) = 0) (n a : ℕ) (hn : n ≤ (R.val (axes 0) : ℕ)) :
    ((faceGridCarrier P axes R w n a).finsetCells.filter (fun u => u (axes 0) < 0)) =
      (runGeometryBox (w + Pi.single (axes 0) (-((a * n : ℕ) : ℤ)))
        (fun j => a * faceFragmentSides P axes R n j)).finsetCells := by
  let C := faceGridCarrier P axes R w n a
  let F := runGeometryBox (w + Pi.single (axes 0) (-((a * n : ℕ) : ℤ)))
        (fun j => a * faceFragmentSides P axes R n j)
  have hlow : C.lower = F.lower := rfl
  have hhigh : F.upper (axes 0) = 0 := by
    simp [F, runGeometryBox, faceFragmentSides, hw]
  have hhigh' (i : Fin 3) (hi : i ≠ axes 0) : F.upper i = C.upper i := by
    simp [F, C, faceGridCarrier, runGeometryBox, faceFragmentSides, Function.update_of_ne hi]
  have hc0 : 0 ≤ C.upper (axes 0) := by
    rw [(faceGridCarrier_normal_bounds P axes R w hw n a hn).2]
    exact Int.natCast_nonneg _
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  change u ∈ C.cells ∧ u (axes 0) < 0 ↔ u ∈ F.cells
  constructor
  · rintro ⟨hu, hneg⟩ i
    refine ⟨(hlow ▸ hu i).1, ?_⟩
    by_cases hi : i = axes 0
    · subst i
      rwa [hhigh]
    · rw [hhigh' i hi]
      exact (hu i).2
  · intro hu
    have hneg : u (axes 0) < 0 := by simpa only [hhigh] using (hu (axes 0)).2
    refine ⟨fun i => ⟨(hlow.symm ▸ hu i).1, ?_⟩, hneg⟩
    by_cases hi : i = axes 0
    · subst i
      exact hneg.trans_le hc0
    · rw [← hhigh' i hi]
      exact (hu i).2

/-- The positive thick grid carrier has the generator charge on the
negative side and its opposite on the positive side. -/
theorem TwoAxisCondition.faceGridCarrier_charges {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (R : ↥P) (v w : Site 3)
    (hw : w (axes 0) = 0) (hvw : ∀ i, Int.ModEq (M : ℤ) (w i) (v i))
    (n a : ℕ) (hn : n ≤ (R.val (axes 0) : ℕ)) (ha : Nat.ModEq M a 1) :
    faceSideCharge P (axes 0) false (faceGridCarrier P axes R w n a).finsetCells =
        faceFragmentCharge P axes R v n ∧
      faceSideCharge P (axes 0) true (faceGridCarrier P axes R w n a).finsetCells =
        -faceFragmentCharge P axes R v n := by
  have hLen (k : ℕ) : Nat.ModEq M (a * k) k := by
    simpa only [one_mul] using ha.mul (Nat.ModEq.refl k)
  have hN : Int.ModEq (M : ℤ) (-((a * n : ℕ) : ℤ)) (-(n : ℤ)) :=
    (Int.natCast_modEq_iff.mpr (hLen n)).neg
  have haV (j : Fin 3) : Int.ModEq (M : ℤ)
      ((w + Pi.single (axes 0) (-((a * n : ℕ) : ℤ)) : Site 3) j)
      ((v + Pi.single (axes 0) (-(n : ℤ)) : Site 3) j) := by
    simp only [Pi.add_apply]
    apply (hvw j).add
    by_cases hj : j = axes 0
    · subst j
      simpa only [Pi.single_eq_same] using hN
    · simp only [Pi.single_eq_of_ne hj]
      exact Int.ModEq.refl 0
  have h0 : faceSideCharge P (axes 0) false (faceGridCarrier P axes R w n a).finsetCells =
      faceFragmentCharge P axes R v n := by
    change finiteRegionCharge P (((faceGridCarrier P axes R w n a).finsetCells).filter
      (fun u => u (axes 0) < 0)) = _
    rw [faceGridCarrier_negative_cells P axes R w hw n a hn]
    have he := hP.finiteRegionCharge_eq_of_box_modEq_three M hM
      (w + Pi.single (axes 0) (-((a * n : ℕ) : ℤ))) (v + Pi.single (axes 0) (-(n : ℤ)))
      (fun j => a * faceFragmentSides P axes R n j) (faceFragmentSides P axes R n)
      haV (fun j => hLen _)
    exact he.trans (finiteRegionCharge_faceFragmentBox P axes R v n)
  refine ⟨h0, ?_⟩
  have he := faceSideCharge_add P (axes 0) (faceGridCarrier P axes R w n a).finsetCells
  rw [h0, (faceGridCarrier_positive_tiling P axes R w n a).charge_eq_zero] at he
  exact eq_neg_of_add_eq_zero_right he

set_option maxHeartbeats 1500000 in
/-- Realize a projected charge by disjoint original-grid carriers crossing
one face. Their count is independent of the lane origin and the requested
gap. Both tangential coordinates have the same private slot schedule. -/
theorem TwoAxisCondition.exists_separated_positive_face_grid_packet {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (c : RectangleChargeRing P) :
    ∃ m : ℕ, ∀ (origin : Site 3) (gap : ℕ),
      ∃ (tile : Fin m → ↥P) (B : Fin m → HalfOpenLatticeBox 3),
        let extent : ℤ := ((a * M : ℕ) : ℤ)
        let pitch : ℤ := extent + (M : ℤ) + (gap : ℤ)
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper j - (B k).lower j ∧
          ((tile k).val j : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k, -extent ≤ (B k).lower (axes 0) ∧
          (B k).lower (axes 0) ≤ -(a : ℤ) ∧
          (a : ℤ) ≤ (B k).upper (axes 0) ∧ (B k).upper (axes 0) ≤ extent) ∧
        (∀ k j, j ≠ axes 0 →
          origin j + (k.val : ℤ) * pitch ≤ (B k).lower j ∧
          (B k).upper j + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) * pitch) ∧
        (∀ k, FiniteRegionTiling P (B k).finsetCells) ∧
        (∑ k, faceSideCharge P (axes 0) false (B k).finsetCells) = c ∧
        (∑ k, faceSideCharge P (axes 0) true (B k).finsetCells) = -c ∧
        (∀ k j, (a : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k, (a : ℤ) ∣ (B k).lower (axes 0) ∧ (a : ℤ) ∣ (B k).upper (axes 0)) := by
  classical
  obtain ⟨m, f, hstrict, htotal⟩ := hP.exists_strict_faceCharge_list axes M hMpos hM c
  refine ⟨m, fun origin gap => ?_⟩
  let R (k : Fin m) : ↥P := (f k).1
  let n (k : Fin m) : ℕ := (f k).2.2.val
  let v (k : Fin m) : Site 3 := faceCatalogueAnchor axes (f k).2.1
  let extent : ℤ := ((a * M : ℕ) : ℤ)
  let pitch : ℤ := extent + (M : ℤ) + (gap : ℤ)
  let w (k : Fin m) (j : Fin 3) : ℤ :=
    if j = axes 0 then 0 else residueLaneStart M (origin j) pitch (v k j) k.val
  let B (k : Fin m) := faceGridCarrier P axes (R k) (w k) (n k) a
  have hv0 (k : Fin m) : v k (axes 0) = 0 := Function.update_self _ _ _
  have hw0 (k : Fin m) : w k (axes 0) = 0 := by simp [w]
  have hres (k : Fin m) (j : Fin 3) : Int.ModEq (M : ℤ) (w k j) (v k j) := by
    by_cases hj : j = axes 0
    · subst j
      rw [hw0 k, hv0 k]
    · simpa only [w, if_neg hj] using
        (residueLaneStart_spec M hMpos (origin j) pitch (v k j) k.val).2.2
  have hside (k : Fin m) (j : Fin 3) : ((R k).val j : ℕ) ≤ M :=
    Nat.le_of_dvd hMpos (hM _ (R k).property j)
  have hwidth (k : Fin m) (j : Fin 3) :
      (B k).upper j - (B k).lower j = ((a * ((R k).val j : ℕ) : ℕ) : ℤ) :=
    faceGridCarrier_width P axes (R k) (w k) (n k) a j
  have hwidthBound (k : Fin m) (j : Fin 3) :
      (B k).upper j - (B k).lower j ≤ extent := by
    rw [hwidth]
    change ((a * ((R k).val j : ℕ) : ℕ) : ℤ) ≤ ((a * M : ℕ) : ℤ)
    exact_mod_cast Nat.mul_le_mul_left a (hside k j)
  have hslots (k : Fin m) (j : Fin 3) (hj : j ≠ axes 0) :
      origin j + (k.val : ℤ) * pitch ≤ (B k).lower j ∧
      (B k).upper j + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) * pitch := by
    have hlo : (B k).lower j = residueLaneStart M (origin j) pitch (v k j) k.val := by
      rw [faceGridCarrier_transverse_lower P axes (R k) (w k) (n k) a j hj]
      exact if_neg hj
    have ⟨hl, hu, _⟩ := residueLaneStart_spec M hMpos (origin j) pitch (v k j) k.val
    rw [← hlo] at hl hu
    refine ⟨hl, ?_⟩
    have hh := hwidthBound k j
    rw [add_mul, one_mul]
    dsimp only [pitch]
    dsimp only [pitch] at hu
    omega
  have hgrid (k : Fin m) (j : Fin 3) :
      (a : ℤ) ≤ (B k).upper j - (B k).lower j ∧
      ((R k).val j : ℤ) ∣ (B k).upper j - (B k).lower j := by
    rw [hwidth]
    constructor
    · exact_mod_cast Nat.le_mul_of_pos_right (n := a) ((R k).val j).property
    · exact_mod_cast dvd_mul_left ((R k).val j : ℕ) a
  have hc (k : Fin m) := hP.faceGridCarrier_charges axes M hM (R k) (v k) (w k)
    (hw0 k) (hres k) (n k) a (hstrict k).2.le haM
  refine ⟨R, B, ?_, hgrid, ?_, hslots, ?_, ?_, ?_, ?_, ?_⟩
  · intro k l hne
    let j := axes 1
    have hj : j ≠ axes 0 := axes.injective.ne (by decide)
    apply HalfOpenLatticeBox.SeparatedOnAxis.disjoint (i := j)
    have hp : 0 ≤ pitch := by dsimp [pitch, extent]; positivity
    obtain hkl | hlk := lt_or_gt_of_ne hne
    · left
      have hkl' : (k.val : ℤ) + 1 ≤ (l.val : ℤ) := by
        have hkl' : k.val < l.val := hkl
        omega
      have hh := mul_le_mul_of_nonneg_right hkl' hp
      have hg := Int.natCast_nonneg gap
      have h₁ := (hslots k j hj).2
      have h₂ := (hslots l j hj).1
      omega
    · right
      have hlk' : (l.val : ℤ) + 1 ≤ (k.val : ℤ) := by
        have hlk' : l.val < k.val := hlk
        omega
      have hh := mul_le_mul_of_nonneg_right hlk' hp
      have hg := Int.natCast_nonneg gap
      have h₁ := (hslots l j hj).2
      have h₂ := (hslots k j hj).1
      omega
  · intro k
    obtain ⟨hl, hr⟩ := faceGridCarrier_normal_bounds P axes (R k) (w k) (hw0 k) (n k) a (hstrict k).2.le
    change (B k).lower (axes 0) = _ at hl
    change (B k).upper (axes 0) = _ at hr
    rw [hl, hr]
    have hn : 0 < n k := (hstrict k).1
    have hpos : 0 < ((R k).val (axes 0) : ℕ) - n k :=
      Nat.sub_pos_of_lt (hstrict k).2
    have hL : a * n k ≤ a * M :=
      Nat.mul_le_mul_left a ((hstrict k).2.le.trans (hside k (axes 0)))
    have hH : a * (((R k).val (axes 0) : ℕ) - n k) ≤ a * M :=
      Nat.mul_le_mul_left a ((Nat.sub_le _ _).trans (hside k (axes 0)))
    exact ⟨neg_le_neg (by exact_mod_cast hL), neg_le_neg (by
        exact_mod_cast Nat.le_mul_of_pos_right (n := a) hn),
      by exact_mod_cast Nat.le_mul_of_pos_right (n := a) hpos, by exact_mod_cast hH⟩
  · intro k
    exact faceGridCarrier_positive_tiling P axes (R k) (w k) (n k) a
  · calc
      _ = ∑ k, faceCatalogueCharge P axes M (f k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (hc k).1
      _ = c := htotal
  · calc
      _ = ∑ k, -faceCatalogueCharge P axes M (f k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (hc k).2
      _ = -c := by rw [Finset.sum_neg_distrib, htotal]
  · intro k j
    rw [hwidth]
    exact_mod_cast dvd_mul_right a ((R k).val j : ℕ)
  · intro k
    obtain ⟨hl, hr⟩ := faceGridCarrier_normal_bounds P axes (R k) (w k) (hw0 k) (n k) a (hstrict k).2.le
    change (B k).lower (axes 0) = _ at hl
    change (B k).upper (axes 0) = _ at hr
    rw [hl, hr]
    refine ⟨dvd_neg.mpr ?_, ?_⟩
    · exact_mod_cast dvd_mul_right a (n k)
    · exact_mod_cast dvd_mul_right a (((R k).val (axes 0) : ℕ) - n k)



end ContinuousRectangleTilings


