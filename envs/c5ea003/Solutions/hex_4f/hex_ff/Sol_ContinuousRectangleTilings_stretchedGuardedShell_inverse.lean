-- Prove2me | solution 1 for ContinuousRectangleTilings.stretchedGuardedShell_inverse
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:23:12.338983+00:00
-- url     : https://prove2.me/submissions/0acced6b-965f-425a-81c5-971448c2e61a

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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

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
# Exact phase-annulus inversion of fragment charges

The outer phase box has M-divisible half-lengths, so every orthant piece
has an explicit original-tile grid tiling. Its annulus therefore has exactly
the negative of the inner region's complete fragment vector. Positive
annulus tilings also inherit the geometric reduction in the number of cuts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators





















theorem orthantFragmentCharge_biUnion {d : ℕ} {ι : Type*} [DecidableEq ι]
    (P : Finset (Box d)) (T : Finset ι) (cells : ι → Finset (Site d))
    (hdisj : (T : Set ι).PairwiseDisjoint cells) (σ : Fin d → Bool) :
    orthantFragmentCharge P (T.biUnion cells) σ =
      ∑ t ∈ T, orthantFragmentCharge P (cells t) σ := by
  classical
  have hfilter : (T.biUnion cells).filter (InCoordinateOrthant σ) =
      T.biUnion (fun t => (cells t).filter (InCoordinateOrthant σ)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hfiltered : (T : Set ι).PairwiseDisjoint
      (fun t => (cells t).filter (InCoordinateOrthant σ)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact Finset.disjoint_left.mp (hdisj hi hj hij)
      (Finset.mem_filter.mp hui).1 (Finset.mem_filter.mp huj).1
  unfold orthantFragmentCharge
  rw [hfilter]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hfiltered













end ContinuousRectangleTilings

end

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
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



















private theorem tileBounds_finsetCells {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    A.latticeBounds_cells]

/-- A finite shell tiling stretches into a disjoint partition with one
expanded carrier for each original tile. -/
theorem stretchedShell_carrier_partition {d : ℕ} {P : Finset (Box d)}
    (φ : Fin d → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i)) (W C : HalfOpenLatticeBox d)
    (T : Finset (AnchoredBox P))
    (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hcover : T.biUnion AnchoredBox.finsetCells = W.finsetCells \ C.finsetCells) :
    let carrier := fun A => stretchedLatticeBox φ A.latticeBounds
    (T : Set (AnchoredBox P)).PairwiseDisjoint (fun A => (carrier A).finsetCells) ∧
      T.biUnion (fun A => (carrier A).finsetCells) =
        (stretchedLatticeBox φ W).finsetCells \ (stretchedLatticeBox φ C).finsetCells := by
  classical
  let cells := fun A : AnchoredBox P => (stretchedLatticeBox φ A.latticeBounds).finsetCells
  have hmem {u v : Site d} (hu : ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1))
      (A : AnchoredBox P) : v ∈ cells A ↔ u ∈ A.finsetCells := by
    change v ∈ (stretchedLatticeBox φ A.latticeBounds).finsetCells ↔ _
    rw [mem_stretched_iff_mem_mesh_cell φ hmono _ u v hu, tileBounds_finsetCells]
  change (T : Set (AnchoredBox P)).PairwiseDisjoint cells ∧ T.biUnion cells = _
  constructor
  · intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono A.latticeBounds hvA
    exact Finset.disjoint_left.mp (hdisj hA hB hne) ((hmem hu A).mp hvA) ((hmem hu B).mp hvB)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨A, hA, hvA⟩
      obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono A.latticeBounds hvA
      have h := Finset.mem_biUnion.mpr ⟨A, hA, (hmem hu A).mp hvA⟩
      rw [hcover, Finset.mem_sdiff] at h
      exact ⟨(mem_stretched_iff_mem_mesh_cell φ hmono W u v hu).mpr h.1,
        fun hC => h.2 ((mem_stretched_iff_mem_mesh_cell φ hmono C u v hu).mp hC)⟩
    · rintro ⟨hvW, hvC⟩
      obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono W hvW
      have h : u ∈ W.finsetCells \ C.finsetCells :=
        Finset.mem_sdiff.mpr ⟨(mem_stretched_iff_mem_mesh_cell φ hmono W u v hu).mp hvW,
          fun hC => hvC ((mem_stretched_iff_mem_mesh_cell φ hmono C u v hu).mpr hC)⟩
      rw [← hcover] at h
      obtain ⟨A, hA, huA⟩ := Finset.mem_biUnion.mp h
      exact ⟨A, hA, (hmem hu A).mpr huA⟩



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









/-- No carrier contained in the guarded outer box introduces an old missed cut. -/
theorem GuardsMissedCuts.not_crosses_of_nested {d : ℕ} {C W B : HalfOpenLatticeBox d}
    (h : C.GuardsMissedCuts W) (hn : B.IsNestedIn W) {i : Fin d}
    (hi : ¬ C.CrossesZero i) : ¬ B.CrossesZero i := by
  intro hB
  by_cases hlo : 0 ≤ C.lower i
  · exact (not_lt_of_ge (((h i).1 hlo).trans (hn i).1)) hB.1
  · have hup : C.upper i ≤ 0 := by
      apply le_of_not_gt
      intro hu
      exact hi ⟨lt_of_not_ge hlo, hu⟩
    exact (not_lt_of_ge ((hn i).2.2.trans ((h i).2 hup))) hB.2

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



private theorem orthantCharge_sdiff {d : ℕ} (P : Finset (Box d))
    (U V : Finset (Site d)) (hv : V ⊆ U) (σ : Fin d → Bool) :
    orthantFragmentCharge P (U \ V) σ =
      orthantFragmentCharge P U σ - orthantFragmentCharge P V σ := by
  classical
  have hf : (U \ V).filter (InCoordinateOrthant σ) =
      U.filter (InCoordinateOrthant σ) \ V.filter (InCoordinateOrthant σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold orthantFragmentCharge
  rw [hf, finiteRegionCharge_sdiff_of_subset]
  intro u hu
  obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hv hu, hs⟩

private theorem nested_of_cells_subset_pos {d : ℕ} {B W : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hSub : B.finsetCells ⊆ W.finsetCells) :
    B.IsNestedIn W := by
  have hlo : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr
    (fun i => ⟨le_rfl, hB i⟩)
  have htop : (fun i => B.upper i - 1) ∈ B.finsetCells := by
    apply (B.mem_finsetCells_iff _).mpr
    intro i
    change B.lower i ≤ B.upper i - 1 ∧ B.upper i - 1 < B.upper i
    have hi := hB i
    omega
  intro i
  have ha := (W.mem_finsetCells_iff _).mp (hSub hlo) i
  have hb := ((W.mem_finsetCells_iff _).mp (hSub htop) i).2
  change B.upper i - 1 < W.upper i at hb
  exact ⟨ha.1, (hB i).le, by omega⟩

private theorem anchor_bounds_finsetCells {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    A.latticeBounds_cells]

/-- Stretch a guarded shell. Its pieces remain original-grid carriers of
the same types, at the exact physical endpoints given by the mesh. -/
theorem stretchedGuardedShell_inverse_p2mProof_429f8a1ea7a0 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (a : ℤ)
    (C₀ W₀ : HalfOpenLatticeBox 4) (hNest : C₀.IsNestedIn W₀)
    (j : Fin 4) (hj : ¬ C₀.CrossesZero j)
    (hPhase : ∀ i ≠ j, if C₀.CrossesZero i then
      (M : ℤ) ∣ W₀.lower i ∧ (M : ℤ) ∣ W₀.upper i else (M : ℤ) ∣ W₀.upper i - W₀.lower i)
    (φ : Fin 4 → ℤ → ℤ) (hMod : ∀ i, AdmissibleChargeMesh M (φ i))
    (hMono : ∀ i, StrictMono (φ i)) (hWide : ∀ i t, a ≤ φ i (t + 1) - φ i t)
    (hCross : ∀ i, (stretchedLatticeBox φ C₀).CrossesZero i ↔ C₀.CrossesZero i)
    (hZero : ∀ i, C₀.CrossesZero i → φ i 0 = 0)
    (hGuard : (stretchedLatticeBox φ C₀).GuardsMissedCuts (stretchedLatticeBox φ W₀))
    (hFat : ∀ i t, W₀.lower i ≤ t → t ≤ W₀.upper i → φ i t ≠ 0 → a ≤ |φ i t|)
    (hTile : FiniteRegionTiling P (W₀.finsetCells \ C₀.finsetCells)) :
    let C := stretchedLatticeBox φ C₀
    let W := stretchedLatticeBox φ W₀
    ∃ T : Finset (AnchoredBox P),
      let B := fun D : AnchoredBox P => stretchedLatticeBox φ D.latticeBounds
      T.card ≤ W₀.finsetCells.card ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
      T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
      (∀ D ∈ T, (B D).IsNestedIn W ∧ ¬ (B D).CrossesZero j ∧
        ∀ i, a ≤ (B D).upper i - (B D).lower i ∧
          ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i) ∧
          ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
          ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
      ∀ σ, (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
        -orthantFragmentCharge P C.finsetCells σ := by
  classical
  dsimp only
  obtain ⟨T, hDisj, hCover⟩ := hTile
  let C := stretchedLatticeBox φ C₀
  let W := stretchedLatticeBox φ W₀
  let B := fun D : AnchoredBox P => stretchedLatticeBox φ D.latticeBounds
  obtain ⟨hDisj', hCover'⟩ := stretchedShell_carrier_partition φ hMono W₀ C₀ T hDisj hCover
  have hNW : C.IsNestedIn W := by
    intro i
    exact ⟨(hMono i).monotone (hNest i).1, (hMono i).monotone (hNest i).2.1,
      (hMono i).monotone (hNest i).2.2⟩
  have hActualPhase (i : Fin 4) (hi : i ≠ j) :
      if C.CrossesZero i then (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i
      else (M : ℤ) ∣ W.upper i - W.lower i := by
    have hp := hPhase i hi
    by_cases hx : C₀.CrossesZero i
    · rw [if_pos ((hCross i).mpr hx)]
      rw [if_pos hx] at hp
      have hF (t : ℤ) (ht : (M : ℤ) ∣ t) : (M : ℤ) ∣ φ i t := by
        have ht' : (M : ℤ) ∣ t - 0 := by simpa only [sub_zero] using ht
        have h := (hMod i).dvd_interval (M : ℤ) 0 t (dvd_refl _) ht'
        rwa [hZero i hx, sub_zero] at h
      exact ⟨hF _ hp.1, hF _ hp.2⟩
    · rw [if_neg (fun he => hx ((hCross i).mp he))]
      rw [if_neg hx] at hp
      exact (hMod i).dvd_interval (M : ℤ) _ _ (dvd_refl _) hp
  have hSub (D : AnchoredBox P) (hD : D ∈ T) : D.finsetCells ⊆ W₀.finsetCells := by
    intro u hu
    have h := Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
    rw [hCover] at h
    exact (Finset.mem_sdiff.mp h).1
  have hAnchor (D : AnchoredBox P) : D.anchor ∈ D.finsetCells := by
    rw [← anchor_bounds_finsetCells]
    apply (D.latticeBounds.mem_finsetCells_iff _).mpr
    intro i
    change D.anchor i ≤ D.anchor i ∧ D.anchor i < D.anchor i + (D.tile.val i : ℤ)
    have h : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).pos
    exact ⟨le_rfl, by omega⟩
  have hCount : T.card ≤ W₀.finsetCells.card := by
    apply Finset.card_le_card_of_injOn AnchoredBox.anchor
    · intro D hD
      exact hSub D hD (hAnchor D)
    · intro A hA D hD he
      by_contra hne
      exact Finset.disjoint_left.mp (hDisj hA hD hne) (hAnchor A) (he.symm ▸ hAnchor D)
  refine ⟨T, hCount, hDisj', hCover', ?_, ?_⟩
  · intro D hD
    have hp (i : Fin 4) : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).pos
    have hDNest : D.latticeBounds.IsNestedIn W₀ := by
      apply nested_of_cells_subset_pos
      · intro i
        change D.anchor i < D.anchor i + (D.tile.val i : ℤ)
        have h := hp i
        omega
      · rw [anchor_bounds_finsetCells]
        exact hSub D hD
    have hb : (B D).IsNestedIn W := by
      intro i
      exact ⟨(hMono i).monotone (hDNest i).1, (hMono i).monotone (hDNest i).2.1,
        (hMono i).monotone (hDNest i).2.2⟩
    refine ⟨hb, hGuard.not_crosses_of_nested hb (fun h => hj ((hCross j).mp h)), ?_⟩
    intro i
    have hBounds := hDNest i
    have hStep : D.latticeBounds.lower i + 1 ≤ D.latticeBounds.upper i := by
      change D.anchor i + 1 ≤ D.anchor i + (D.tile.val i : ℤ)
      have h := hp i
      omega
    have hstep' := (hMono i).monotone hStep
    have hwide := hWide i (D.latticeBounds.lower i)
    have hgrid : (D.tile.val i : ℤ) ∣ D.latticeBounds.upper i - D.latticeBounds.lower i := by
      change (D.tile.val i : ℤ) ∣ D.anchor i + (D.tile.val i : ℤ) - D.anchor i
      simp
    have hgrid' := (hMod i).dvd_interval (D.tile.val i : ℤ) _ _
      (by exact_mod_cast hM D.tile.val D.tile.property i) hgrid
    refine ⟨?_, hgrid', hFat i _ hBounds.1 (hBounds.2.1.trans hBounds.2.2),
      hFat i _ (hBounds.1.trans hBounds.2.1) hBounds.2.2⟩
    change a ≤ φ i (D.latticeBounds.upper i) - φ i (D.latticeBounds.lower i)
    omega
  · intro σ
    rw [← orthantFragmentCharge_biUnion P T (fun D => (B D).finsetCells) hDisj' σ, hCover',
      orthantCharge_sdiff P _ _ hNW.finsetCells_subset σ,
      guarded_orthant_zero hP M hM C W hNW hGuard j hActualPhase σ, zero_sub]































end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.stretchedGuardedShell_inverse_p2mProof_429f8a1ea7a0 := @ContinuousRectangleTilings.stretchedGuardedShell_inverse_p2mProof_429f8a1ea7a0
