-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_guardedCompactShell
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:23:09.831278+00:00
-- url     : https://prove2.me/submissions/8c29eee6-5f4c-4950-a244-679836a1c196

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {m n : ℕ}







































/-- Any two distinct coordinate directions can be moved to the first two axes. -/
theorem exists_two_axis_reindex {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∃ e : Fin (2 + (d - 2)) ≃ Fin d,
      e ((0 : Fin 2).castAdd (d - 2)) = i ∧
      e ((1 : Fin 2).castAdd (d - 2)) = j := by
  classical
  have hd : 2 ≤ d := by
    by_contra h
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    exact hij (Fin.ext (hi.trans hj.symm))
  let f : Fin 2 → Fin d := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hd⟩
  let g : Fin 2 → Fin d := ![i, j]
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin d => z.val) h)
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hdim : 2 + (d - 2) = d := by omega
  let e : Fin (2 + (d - 2)) ≃ Fin d := (finCongr hdim).trans σ
  refine ⟨e, ?_, ?_⟩
  · change σ ((finCongr hdim) ((0 : Fin 2).castAdd (d - 2))) = i
    have hc : (finCongr hdim) ((0 : Fin 2).castAdd (d - 2)) = f 0 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 0
  · change σ ((finCongr hdim) ((1 : Fin 2).castAdd (d - 2))) = j
    have hc : (finCongr hdim) ((1 : Fin 2).castAdd (d - 2)) = f 1 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 1



end ContinuousRectangleTilings

/-!
# Charge factors with two complementary axes

The two-axis condition makes the factors from the complementary axes
generate the unit ideal. The product of the common-length factors on the
remaining axes kills these generators, since each original tile has zero charge.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators









/-- The product of the two common-length side factors vanishes in the
four-dimensional charge quotient. The axis order lists the two factors
first and their complementary axes last. -/
theorem TwoAxisCondition.twoAxisCharge_eq_zero {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (axes : Fin 4 ≃ Fin 4) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M) :
    geometricFactor (chargeCoordinate palette (axes 0) : RectangleChargeRing palette) M *
    geometricFactor (chargeCoordinate palette (axes 1) : RectangleChargeRing palette) M = 0 := by
  have h := hP.complementaryTwoAxisCharge_eq_zero (n := 2) axes M hM
  rw [Fin.prod_univ_two] at h
  exact h

end ContinuousRectangleTilings

/-!
# Algebraic compression of rectangular runs

Contiguous interval sums compress exactly, without a coprimality condition.
Pairwise annihilation removes every product term containing two long runs.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators





/-- The common-length factors annihilate on any two distinct axes in dimension four. -/
theorem TwoAxisCondition.twoAxisCharge_eq_zero_of_ne {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (i j : Fin 4) (hij : i ≠ j) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ k : Fin 4, (R k : ℕ) ∣ M) :
    geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
      geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M = 0 := by
  obtain ⟨e, he0, he1⟩ := exists_two_axis_reindex i j hij
  change e (0 : Fin 4) = i at he0
  change e (1 : Fin 4) = j at he1
  simpa only [he0, he1] using hP.twoAxisCharge_eq_zero e M hM







end ContinuousRectangleTilings

/-!
# Geometric core and run decomposition

Each axis is cut at a bounded residue-core endpoint. The resulting 2^d
half-open boxes form an actual disjoint partition, including empty pieces.
In dimension four all pieces with two M-divisible tail axes have zero
charge under P. The surviving pieces are the bounded core and literal
single-axis rods, at their exact translated positions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators















































theorem TwoAxisCondition.rectangleCharge_eq_zero_of_two_multiple_sides
    {palette : Finset (Box 4)} (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (side : Fin 4 → ℕ) (i j : Fin 4) (hij : i ≠ j)
    (hi : M ∣ side i) (hj : M ∣ side j) : rectangleCharge palette side = 0 := by
  classical
  let f (k : Fin 4) : RectangleChargeRing palette :=
    geometricFactor (chargeCoordinate palette k : RectangleChargeRing palette) (side k)
  have hpair : f i * f j = 0 := by
    obtain ⟨u, hu⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette i : RectangleChargeRing palette) hi
    obtain ⟨v, hv⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette j : RectangleChargeRing palette) hj
    dsimp [f]
    rw [hu, hv]
    calc
      _ = (geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
          geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M) * (u * v) := by ring
      _ = 0 := by rw [hP.twoAxisCharge_eq_zero_of_ne i j hij M hM, zero_mul]
  rw [rectangleCharge_eq_prod]
  change (∏ k : Fin 4, f k) = 0
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [← mul_assoc, hpair, zero_mul]

























end ContinuousRectangleTilings

end

/-!
# Admissible stretching and exact charge statements

Unit increments congruent to one preserve interval-length residues and
original-grid divisibility. This preserves original tileability and total
charge. Individual three-dimensional rectangle charges are periodic under
P. In dimension four only mixed two-axis corrections vanish in general;
the annulus argument does not identify a compressed fragment with its stretch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











































theorem TwoAxisCondition.latticeBoxCharge_zero_of_two_multiple_sides_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : (M : ℤ) ∣ B.upper i - B.lower i) (hj : (M : ℤ) ∣ B.upper j - B.lower j) :
    finiteRegionCharge P B.finsetCells = 0 := by
  have hdvd (k : Fin 4) (hk : (M : ℤ) ∣ B.upper k - B.lower k) : M ∣ latticeBoxSideLengths B k := by
    have hcast : ((latticeBoxSideLengths B k : ℕ) : ℤ) = B.upper k - B.lower k :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hordered k))
    rw [← hcast] at hk
    exact_mod_cast hk
  have hc := hP.rectangleCharge_eq_zero_of_two_multiple_sides M hM
    (latticeBoxSideLengths B) i j hij (hdvd i hi) (hdvd j hj)
  have h := finiteRegionCharge_runGeometryBox P B.lower (latticeBoxSideLengths B)
  rw [runGeometryBox_sideLengths_eq _ hordered] at h
  change finiteRegionCharge P B.finsetCells = _ at h
  rw [h, hc, mul_zero]









end ContinuousRectangleTilings

end

/-!
# Axis peeling for nested half-open boxes

Each site outside the inner box has a first coordinate outside its inner
interval. The sign of that failure selects the lower or upper slab. The
result also handles boundary contact through slabs with zero width.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings









theorem shellSlab_ordered {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    (hnest : inner.IsNestedIn outer) (i : Fin d) (upper : Bool) (j : Fin d) :
    (shellSlab outer inner i upper).lower j ≤ (shellSlab outer inner i upper).upper j := by
  obtain ⟨hlo, hi, hhi⟩ := hnest j
  rcases lt_trichotomy j i with hji | rfl | hij
  · simpa [shellSlab, ne_of_lt hji, hji] using hi
  · cases upper
    · simpa [shellSlab] using hlo
    · simpa [shellSlab] using hhi
  · simpa [shellSlab, ne_of_gt hij, not_lt_of_ge hij.le] using hlo.trans (hi.trans hhi)







open scoped BigOperators







/-- A shell whose widths and endpoint gaps are divisible by the sides of
one palette tile can be filled with copies of that tile. -/
theorem alignedSingleTileShellTiling {d : ℕ} {P : Finset (Box d)}
    {outer inner : HalfOpenLatticeBox d} (R : ↥P) (hnest : inner.IsNestedIn outer)
    (houter : ∀ i, (R.val i : ℤ) ∣ outer.upper i - outer.lower i)
    (hinner : ∀ i, (R.val i : ℤ) ∣ inner.upper i - inner.lower i)
    (hlower : ∀ i, (R.val i : ℤ) ∣ inner.lower i - outer.lower i)
    (hupper : ∀ i, (R.val i : ℤ) ∣ outer.upper i - inner.upper i) :
    FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  apply finiteRegionTiling_shell_of_slabs hnest
  intro i upper
  have hdvd (j : Fin d) : (R.val j : ℤ) ∣
      (shellSlab outer inner i upper).upper j - (shellSlab outer inner i upper).lower j := by
    by_cases hji : j = i
    · subst j
      rw [shellSlab_normal_width]
      cases upper
      · exact hlower i
      · exact hupper i
    · rw [shellSlab_transverse_width outer inner hji upper]
      split
      · exact hinner j
      · exact houter j
  obtain ⟨T, _, hDisj, hcover⟩ := exists_multipleGridTiling (shellSlab outer inner i upper)
    R (shellSlab_ordered hnest i upper) hdvd
  exact ⟨T, hDisj, hcover⟩



end ContinuousRectangleTilings

/-!
# Positive phase annuli with bounded collars

Round up the carrier widths on its original tile grid. Round the two
outer endpoint distances up on the common phase grid, with clearance for
the normal-band filler. Both successive shells then tile positively.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



























/-- One threshold works for all choices of the second axis at fixed tangent. -/
theorem TwoAxisCondition.exists_uniform_tangentBandTiling_threshold {d : ℕ} {P : Finset (Box d)}
    (hP : TwoAxisCondition P) (j : Fin d) :
    ∃ cutoff : ℕ, ∀ (i : Fin d), i ≠ j → ∀ (B : HalfOpenLatticeBox d),
      (cutoff : ℤ) ≤ B.upper i - B.lower i → (cutoff : ℤ) ≤ B.upper j - B.lower j →
      (∀ k, B.lower k ≤ B.upper k) →
      (∀ R ∈ P, ∀ k ≠ i, k ≠ j → (R k : ℤ) ∣ B.upper k - B.lower k) →
      FiniteRegionTiling P B.finsetCells := by
  classical
  let normals := (Finset.univ : Finset (Fin d)).erase j
  have hlocal (i : ↥normals) := hP.exists_twoAxisBandTiling_threshold
    (Finset.mem_erase.mp i.property).1
  let thresholds (i : ↥normals) := (hlocal i).choose
  let cutoff := normals.attach.sup thresholds
  refine ⟨cutoff, fun i hi B hI hJ horder hdvd => ?_⟩
  let k : ↥normals := ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
  have hle : thresholds k ≤ cutoff := Finset.le_sup (f := thresholds) (Finset.mem_attach normals k)
  have hle' : ((thresholds k : ℕ) : ℤ) ≤ (cutoff : ℤ) := by exact_mod_cast hle
  exact (hlocal k).choose_spec B (hle'.trans hI) (hle'.trans hJ) horder hdvd







end ContinuousRectangleTilings

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











namespace HalfOpenLatticeBox











end HalfOpenLatticeBox



private theorem guardedOrthantBox_cells {d : ℕ} (C W : HalfOpenLatticeBox d)
    (hn : C.IsNestedIn W) (σ : Fin d → Bool)
    (hside : ∀ i, ¬ C.CrossesZero i → ∀ u ∈ W.finsetCells,
      if σ i then 0 ≤ u i else u i < 0) :
    (guardedOrthantBox C W σ).finsetCells =
      W.finsetCells.filter (InCoordinateOrthant σ) := by
  ext u
  rw [Finset.mem_filter, (guardedOrthantBox C W σ).mem_finsetCells_iff, W.mem_finsetCells_iff]
  constructor
  · intro hu
    have hw : u ∈ W.cells := by
      intro i
      have hh := hu i
      have hnest := hn i
      by_cases hi : C.CrossesZero i
      · have hl := hi.1
        have hh' := hi.2
        cases he : σ i <;> simp [guardedOrthantBox, hi, he] at hh <;> omega
      · simpa [guardedOrthantBox, hi] using hh
    refine ⟨hw, fun i => ?_⟩
    by_cases hi : C.CrossesZero i
    · have hh := hu i
      cases he : σ i <;> simp [guardedOrthantBox, hi, he] at hh ⊢ <;> omega
    · exact hside i hi u ((W.mem_finsetCells_iff u).mpr hw)
  · rintro ⟨hu, hs⟩ i
    have hh := hu i
    have hs' := hs i
    by_cases hi : C.CrossesZero i
    · cases he : σ i <;> simp [guardedOrthantBox, hi, he] at hs' ⊢ <;> omega
    · simpa [guardedOrthantBox, hi] using hh

private theorem guarded_orthant_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (C W : HalfOpenLatticeBox 4) (hn : C.IsNestedIn W) (hguard : C.GuardsMissedCuts W)
    (j : Fin 4)
    (hphase : ∀ i ≠ j, if C.CrossesZero i then
      (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i else (M : ℤ) ∣ W.upper i - W.lower i)
    (σ : Fin 4 → Bool) : orthantFragmentCharge P W.finsetCells σ = 0 := by
  classical
  by_cases hside : ∀ i, ¬ C.CrossesZero i → ∀ u ∈ W.finsetCells,
      if σ i then 0 ≤ u i else u i < 0
  · let B := guardedOrthantBox C W σ
    have hB := guardedOrthantBox_cells C W hn σ hside
    have hwidth (i : Fin 4) (hi : i ≠ j) : (M : ℤ) ∣ B.upper i - B.lower i := by
      have he := hphase i hi
      by_cases hx : C.CrossesZero i
      · rw [if_pos hx] at he
        cases hσ : σ i
        · simpa [B, guardedOrthantBox, hx, hσ] using (dvd_neg.mpr he.1)
        · simpa [B, guardedOrthantBox, hx, hσ] using he.2
      · simpa [B, guardedOrthantBox, hx] using he
    have hordered (i : Fin 4) : B.lower i ≤ B.upper i := by
      have hi := hn i
      by_cases hx : C.CrossesZero i
      · have h := hx
        unfold HalfOpenLatticeBox.CrossesZero at h
        cases hσ : σ i <;> simp [B, guardedOrthantBox, hx, hσ] <;> omega
      · simpa [B, guardedOrthantBox, hx] using (hi.1.trans (hi.2.1.trans hi.2.2))
    obtain ⟨u, v, huv, hu, hv⟩ : ∃ u v : Fin 4, u ≠ v ∧ u ≠ j ∧ v ≠ j := by
      fin_cases j
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    unfold orthantFragmentCharge
    rw [← hB]
    exact hP.latticeBoxCharge_zero_of_two_multiple_sides_four M hM B hordered u v huv
      (hwidth u hu) (hwidth v hv)
  · push Not at hside
    obtain ⟨i, hi, u, hu, hσ⟩ := hside
    have hw := (W.mem_finsetCells_iff u).mp hu i
    have hempty : W.finsetCells.filter (InCoordinateOrthant σ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv, hvσ⟩ := Finset.mem_filter.mp hv
      have hvw := (W.mem_finsetCells_iff v).mp hv i
      have hlo : 0 ≤ C.lower i ∨ C.upper i ≤ 0 := by
        unfold HalfOpenLatticeBox.CrossesZero at hi
        omega
      have hvσ' := hvσ i
      cases hs : σ i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hσ hvσ'
      · rcases hlo with h | h
        · have hh := (hguard i).1 h
          omega
        · have hh := (hguard i).2 h
          omega
      · rcases hlo with h | h
        · have hh := (hguard i).1 h
          omega
        · have hh := (hguard i).2 h
          omega
    simp [orthantFragmentCharge, hempty, finiteRegionCharge]

/-- For an original-grid carrier with a missed cut, enlarge all untethered
unused intervals on their own side and peel in the actual cut coordinates.
The resulting positive shell introduces no old missed cut. -/
theorem TwoAxisCondition.exists_guardedCompactShell_p2mProof_194abe23041a {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin 4) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox 4) (R : ↥P),
      (∀ i, C.lower i ≤ C.upper i) → (cutoff : ℤ) ≤ C.upper j - C.lower j →
      ¬ C.CrossesZero j → (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ W : HalfOpenLatticeBox 4, C.IsNestedIn W ∧ C.GuardsMissedCuts W ∧
        W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i, C.lower i - W.lower i < (cutoff : ℤ) + 2 * (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        (∀ i ≠ j, if C.CrossesZero i then
          (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i else (M : ℤ) ∣ W.upper i - W.lower i) ∧
        FiniteRegionTiling P (W.finsetCells \ C.finsetCells) ∧
        (∀ σ, orthantFragmentCharge P W.finsetCells σ = 0) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_uniform_tangentBandTiling_threshold j
  refine ⟨cutoff, ?_⟩
  intro C R hOrd hJ hJmiss hR
  let width (i : Fin 4) := C.upper i - C.lower i
  let r (i : Fin 4) := roundUpMultiple M (width i)
  have hRound (i : Fin 4) := roundUpMultiple_spec hMpos (width i)
  have hPad (i : Fin 4) : 0 ≤ r i - width i ∧ r i - width i < (M : ℤ) := by
    have hh := (hRound i).2
    change width i ≤ r i ∧ r i < width i + (M : ℤ) at hh
    omega
  let left (i : Fin 4) := i ≠ j ∧ C.upper i ≤ 0
  let right (i : Fin 4) := i ≠ j ∧ 0 < C.upper i
  let A : HalfOpenLatticeBox 4 := ⟨
    fun i => if left i then C.lower i - (r i - width i) else C.lower i,
    fun i => if right i then C.upper i + (r i - width i) else C.upper i⟩
  have hCA : C.IsNestedIn A := by
    intro i
    have hh := (hPad i).1
    have ho := hOrd i
    change (if left i then C.lower i - (r i - width i) else C.lower i) ≤ C.lower i ∧
      C.lower i ≤ C.upper i ∧ C.upper i ≤
        (if right i then C.upper i + (r i - width i) else C.upper i)
    constructor
    · split <;> omega
    · exact ⟨ho, by split <;> omega⟩
  have hAwidth (i : Fin 4) (hi : i ≠ j) : A.upper i - A.lower i = r i := by
    have hw : width i = C.upper i - C.lower i := rfl
    by_cases hm : C.upper i ≤ 0
    · have hm' := not_lt_of_ge hm
      simp [A, left, right, hi, hm, hm']
      omega
    · have hm' := lt_of_not_ge hm
      simp [A, left, right, hi, hm, hm']
      omega
  have hAloJ : A.lower j = C.lower j := by simp [A, left]
  have hAhiJ : A.upper j = C.upper j := by simp [A, right]
  have hRdiv (i : Fin 4) : (R.val i : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast hM R.val R.property i
  have hdiff (i : Fin 4) : (R.val i : ℤ) ∣ r i - width i :=
    dvd_sub ((hRdiv i).trans (hRound i).1) (hR i)
  have hAC : FiniteRegionTiling P (A.finsetCells \ C.finsetCells) := by
    refine alignedSingleTileShellTiling R hCA ?_ hR ?_ ?_
    · intro i
      by_cases hi : i = j
      · subst i
        simpa only [hAloJ, hAhiJ] using hR j
      · rw [hAwidth i hi]
        exact (hRdiv i).trans (hRound i).1
    · intro i
      change (R.val i : ℤ) ∣ C.lower i - (if left i then C.lower i - (r i - width i) else C.lower i)
      split
      · convert hdiff i using 1
        ring
      · simp
    · intro i
      change (R.val i : ℤ) ∣
        (if right i then C.upper i + (r i - width i) else C.upper i) - C.upper i
      split
      · simpa only [add_sub_cancel_left] using hdiff i
      · simp
  let n (i : Fin 4) := roundUpMultiple M ((cutoff : ℤ) - A.lower i)
  let p (i : Fin 4) := roundUpMultiple M ((cutoff : ℤ) + A.upper i)
  have hn (i : Fin 4) := roundUpMultiple_spec hMpos ((cutoff : ℤ) - A.lower i)
  have hp (i : Fin 4) := roundUpMultiple_spec hMpos ((cutoff : ℤ) + A.upper i)
  let W : HalfOpenLatticeBox 4 :=
    ⟨fun i => if C.CrossesZero i then -n i else A.lower i,
     fun i => if C.CrossesZero i then p i else A.upper i⟩
  have hMiss (i : Fin 4) (hi : ¬ C.CrossesZero i) :
      W.lower i = A.lower i ∧ W.upper i = A.upper i :=
    ⟨if_neg hi, if_neg hi⟩
  have hCross (i : Fin 4) (hi : C.CrossesZero i) :
      W.lower i = -n i ∧ W.upper i = p i :=
    ⟨if_pos hi, if_pos hi⟩
  have hGaps (i : Fin 4) (hi : C.CrossesZero i) :
      (cutoff : ℤ) ≤ A.lower i - W.lower i ∧ (cutoff : ℤ) ≤ W.upper i - A.upper i := by
    have hlo : (cutoff : ℤ) - A.lower i ≤ n i := (hn i).2.1
    have hhi : (cutoff : ℤ) + A.upper i ≤ p i := (hp i).2.1
    rw [(hCross i hi).1, (hCross i hi).2]
    omega
  have hAW : A.IsNestedIn W := by
    intro i
    have hmid := (hCA i).1.trans ((hCA i).2.1.trans (hCA i).2.2)
    by_cases hi : C.CrossesZero i
    · have h := hGaps i hi
      have hn := Int.natCast_nonneg cutoff
      exact ⟨by omega, hmid, by omega⟩
    · rw [(hMiss i hi).1, (hMiss i hi).2]
      exact ⟨le_rfl, hmid, le_rfl⟩
  have hCW : C.IsNestedIn W := fun i =>
    ⟨(hAW i).1.trans (hCA i).1, hOrd i, (hCA i).2.2.trans (hAW i).2.2⟩
  have hGuard : C.GuardsMissedCuts W := by
    intro i
    constructor
    · intro hlo
      have hx : ¬ C.CrossesZero i := fun hh => (not_lt_of_ge hlo) hh.1
      rw [(hMiss i hx).1]
      by_cases hu : C.upper i ≤ 0
      · have he : C.lower i = C.upper i := by have ho := hOrd i; omega
        have hr : r i - width i = 0 := by
          simp [r, width, he, roundUpMultiple]
        simp [A, hr, hlo]
      · simpa [A, left, hu] using hlo
    · intro hhi
      have hx : ¬ C.CrossesZero i := fun hh => (not_lt_of_ge hhi) hh.2
      rw [(hMiss i hx).2]
      simpa [A, right, not_lt_of_ge hhi] using hhi
  have hWloJ := (hMiss j hJmiss).1.trans hAloJ
  have hWhiJ := (hMiss j hJmiss).2.trans hAhiJ
  have hPhase (i : Fin 4) (hi : i ≠ j) :
      if C.CrossesZero i then (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i
      else (M : ℤ) ∣ W.upper i - W.lower i := by
    by_cases hx : C.CrossesZero i
    · rw [if_pos hx, (hCross i hx).1, (hCross i hx).2]
      exact ⟨dvd_neg.mpr (hn i).1, (hp i).1⟩
    · rw [if_neg hx, (hMiss i hx).1, (hMiss i hx).2, hAwidth i hi]
      exact (hRound i).1
  have hWdiv (i : Fin 4) (hi : i ≠ j) : (M : ℤ) ∣ W.upper i - W.lower i := by
    have h := hPhase i hi
    split at h
    · exact dvd_sub h.2 h.1
    · exact h
  have hWA : FiniteRegionTiling P (W.finsetCells \ A.finsetCells) := by
    apply finiteRegionTiling_shell_of_slabs hAW
    intro i upper
    by_cases hx : C.CrossesZero i
    · have hi : i ≠ j := fun h => hJmiss (h ▸ hx)
      apply hfill i hi
      · rw [shellSlab_normal_width]
        cases upper
        · exact (hGaps i hx).1
        · exact (hGaps i hx).2
      · rw [shellSlab_transverse_width W A hi.symm]
        split
        · rwa [hAloJ, hAhiJ]
        · rwa [hWloJ, hWhiJ]
      · exact shellSlab_ordered hAW i upper
      · intro tile ht k hki hkj
        have hTile : (tile k : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM tile ht k
        apply hTile.trans
        rw [shellSlab_transverse_width W A hki]
        split
        · rw [hAwidth k hkj]
          exact (hRound k).1
        · exact hWdiv k hkj
    · have hw : (shellSlab W A i upper).upper i = (shellSlab W A i upper).lower i := by
        have hh := shellSlab_normal_width W A i upper
        rw [(hMiss i hx).1, (hMiss i hx).2] at hh
        simp only [sub_self, ite_self] at hh
        omega
      have hempty : (shellSlab W A i upper).finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hh := ((shellSlab W A i upper).mem_finsetCells_iff u).mp hu i
        omega
      rw [hempty]
      exact FiniteRegionTiling.empty P
  refine ⟨W, hCW, hGuard, hWloJ, hWhiJ, ?_, hPhase,
    FiniteRegionTiling.union_shells hCA.finsetCells_subset hAW.finsetCells_subset hWA hAC,
    guarded_orthant_zero hP M hM C W hCW hGuard j hPhase⟩
  intro i
  have hm : (0 : ℤ) < M := by exact_mod_cast hMpos
  have hc := Int.natCast_nonneg cutoff
  have hpad := (hPad i).2
  have hlow : C.lower i - A.lower i < (M : ℤ) := by
    change C.lower i - (if left i then C.lower i - (r i - width i) else C.lower i) < _
    split <;> omega
  have hhigh : A.upper i - C.upper i < (M : ℤ) := by
    change (if right i then C.upper i + (r i - width i) else C.upper i) - C.upper i < _
    split <;> omega
  by_cases hi : C.CrossesZero i
  · have hn' : n i < (cutoff : ℤ) - A.lower i + (M : ℤ) := (hn i).2.2
    have hp' : p i < (cutoff : ℤ) + A.upper i + (M : ℤ) := (hp i).2.2
    rw [(hCross i hi).1, (hCross i hi).2]
    omega
  · rw [(hMiss i hi).1, (hMiss i hi).2]
    omega







































end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedCompactShell_p2mProof_194abe23041a := @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedCompactShell_p2mProof_194abe23041a
