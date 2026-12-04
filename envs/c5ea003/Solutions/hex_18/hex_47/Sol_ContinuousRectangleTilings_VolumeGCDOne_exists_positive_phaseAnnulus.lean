-- Prove2me | solution 1 for ContinuousRectangleTilings.VolumeGCDOne.exists_positive_phaseAnnulus
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:37:00.56548+00:00
-- url     : https://prove2.me/submissions/c6cf0bf6-e6c5-4c48-a70e-e45acdd38eb7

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
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# The finite arithmetic test for a rectangle palette

These lemmas formalize manuscript lines 58--63. Volume gcd one forces gcd
one on each individual axis. Consequently the two-axis condition need only
be checked at primes occurring among the finitely many side lengths.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators



theorem axis_gcd_dvd_volume_gcd {d : ℕ} (palette : Finset (Box d)) (i : Fin d) :
    palette.gcd (fun R => (R i : ℕ)) ∣ palette.gcd volume := by
  apply Finset.dvd_gcd
  intro R hR
  exact (Finset.gcd_dvd hR).trans (side_dvd_volume R i)

theorem VolumeGCDOne.axis_gcd_eq_one {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (i : Fin d) :
    palette.gcd (fun R => (R i : ℕ)) = 1 := by
  apply Nat.dvd_one.mp
  have h := axis_gcd_dvd_volume_gcd palette i
  rw [show palette.gcd volume = 1 from hV] at h
  exact h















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











theorem phaseOrthantBox_finsetCells {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    (phaseOrthantBox M negative positive σ).finsetCells =
      (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) := by
  classical
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hu
    constructor
    · intro i
      have h := hu i
      have hn := Int.natCast_nonneg (M * negative i)
      have hp := Int.natCast_nonneg (M * positive i)
      cases hσ : σ i <;> simp only [phaseOrthantBox, phaseOuterBox, hσ, Bool.false_eq_true,
        if_false, if_true] at h ⊢ <;> omega
    · intro i
      have h := hu i
      cases hσ : σ i with
      | false =>
        simp only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false] at h
        simpa only [hσ, Bool.false_eq_true, if_false] using h.2
      | true =>
        simp only [phaseOrthantBox, hσ, if_true] at h
        simpa only [hσ, if_true] using h.1
  · rintro ⟨hu, horth⟩ i
    have h := hu i
    have ho := horth i
    cases hσ : σ i <;> simp only [phaseOrthantBox, phaseOuterBox, hσ,
      Bool.false_eq_true, if_false, if_true] at h ho ⊢ <;> omega

/-- Every orthant portion of a phase box has a positive tiling by any
single palette tile whose sides divide M. -/
theorem exists_phaseOrthantGridTiling {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (phaseOrthantBox M negative positive σ).finsetCells := by
  apply exists_multipleGridTiling
  · intro i
    have hn := Int.natCast_nonneg (M * negative i)
    have hp := Int.natCast_nonneg (M * positive i)
    cases hσ : σ i <;> simp only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false, if_true] <;> omega
  · intro i
    have hn : (R.val i : ℤ) ∣ ((M * negative i : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (hM i) (negative i)
    have hp : (R.val i : ℤ) ∣ ((M * positive i : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (hM i) (positive i)
    cases hσ : σ i with
    | false => simpa only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false, zero_sub, neg_neg] using hn
    | true => simpa only [phaseOrthantBox, hσ, if_true, sub_zero] using hp

theorem phaseOuterBox_fragmentCharge_eq_zero {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    orthantFragmentCharge P (phaseOuterBox M negative positive).finsetCells σ = 0 := by
  classical
  obtain ⟨T, _, hdisj, hcover⟩ := exists_phaseOrthantGridTiling R M hM negative positive σ
  unfold orthantFragmentCharge
  rw [← phaseOrthantBox_finsetCells, ← hcover]
  exact finiteRegionCharge_tile_union T hdisj



/-- The exact complete incidence-vector inverse furnished by the phase annulus. -/
theorem phase_annulus_fragment_inverse {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (inner : Finset (Site d)) (hinner : inner ⊆ (phaseOuterBox M negative positive).finsetCells) :
    orthantFragmentCharge P ((phaseOuterBox M negative positive).finsetCells \ inner) =
      -orthantFragmentCharge P inner := by
  classical
  funext σ
  have hfilter :
      ((phaseOuterBox M negative positive).finsetCells \ inner).filter (InCoordinateOrthant σ) =
        (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) \
          inner.filter (InCoordinateOrthant σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : inner.filter (InCoordinateOrthant σ) ⊆
      (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨hinner (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  change finiteRegionCharge P (((phaseOuterBox M negative positive).finsetCells \ inner).filter
    (InCoordinateOrthant σ)) = -finiteRegionCharge P (inner.filter (InCoordinateOrthant σ))
  rw [hfilter, finiteRegionCharge_sdiff_of_subset P _ _ hsub]
  have hzero := phaseOuterBox_fragmentCharge_eq_zero R M hM negative positive σ
  change finiteRegionCharge P ((phaseOuterBox M negative positive).finsetCells.filter
    (InCoordinateOrthant σ)) = 0 at hzero
  rw [hzero, zero_sub]















end ContinuousRectangleTilings

end

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators



/-- Uniformly large normal widths can be filled by bands of original tile
widths on every coordinate axis. -/
theorem VolumeGCDOne.eventually_sum_of_axis_lengths {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) :
    ∃ cutoff : ℕ, ∀ (i : Fin d) (n : ℕ), cutoff ≤ n →
      ∃ c : Box d → ℕ, (∑ R ∈ P, c R * (R i : ℕ)) = n := by
  classical
  have h (i : Fin d) := eventually_sum_of_lengths P (fun R => (R i : ℕ))
    (hV.axis_gcd_eq_one i)
  let threshold (i : Fin d) := (h i).choose
  refine ⟨Finset.univ.sup threshold, ?_⟩
  intro i n hn
  exact (h i).choose_spec n ((Finset.le_sup (f := threshold) (Finset.mem_univ i)).trans hn)

end ContinuousRectangleTilings

/-!
# Positive tilings by normal bands

A rectangle can have arbitrary sufficiently large width in one direction
provided its transverse widths are common multiples of the palette sides.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators



namespace FiniteRegionTiling







end FiniteRegionTiling



namespace HalfOpenLatticeBox

















end HalfOpenLatticeBox

/-- The filling threshold is uniform over directions and arbitrary aligned
transverse sizes. This only uses the volume gcd condition. -/
theorem VolumeGCDOne.exists_axisBandTiling_threshold {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) :
    ∃ cutoff : ℕ, ∀ (B : HalfOpenLatticeBox d) (i : Fin d),
      (cutoff : ℤ) ≤ B.upper i - B.lower i →
      (∀ j ≠ i, B.lower j ≤ B.upper j) →
      (∀ R : ↥P, ∀ j ≠ i, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P B.finsetCells := by
  classical
  obtain ⟨cutoff, hcut⟩ := hV.eventually_sum_of_axis_lengths
  refine ⟨cutoff, fun B i hw hordered hdvd => ?_⟩
  let n := (B.upper i - B.lower i).toNat
  have hn : (n : ℤ) = B.upper i - B.lower i :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg cutoff).trans hw)
  obtain ⟨c, hc⟩ := hcut i n (by exact_mod_cast (show (cutoff : ℤ) ≤ (n : ℤ) by rwa [hn]))
  have hT := B.axisSlab_tiling_of_sum_widths i (B.lower i) P Finset.Subset.rfl
    c hordered (fun R hR => hdvd ⟨R, hR⟩)
  rwa [hc, hn, add_sub_cancel, HalfOpenLatticeBox.axisSlab_eq_self] at hT

end ContinuousRectangleTilings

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

/-- An aligned shell tiles positively once each of its nonzero gaps exceeds a
fixed threshold. Both boxes have transverse widths divisible by the palette. -/
theorem VolumeGCDOne.exists_alignedShellTiling_threshold {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox d), inner.IsNestedIn outer →
      (∀ R : ↥P, ∀ j, (R.val j : ℤ) ∣ outer.upper j - outer.lower j) →
      (∀ R : ↥P, ∀ j, (R.val j : ℤ) ∣ inner.upper j - inner.lower j) →
      (∀ i, inner.lower i - outer.lower i = 0 ∨ (cutoff : ℤ) ≤ inner.lower i - outer.lower i) →
      (∀ i, outer.upper i - inner.upper i = 0 ∨ (cutoff : ℤ) ≤ outer.upper i - inner.upper i) →
      FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  obtain ⟨cutoff, hfill⟩ := hV.exists_axisBandTiling_threshold
  refine ⟨cutoff, fun outer inner hnest houter hinner hlower hupper => ?_⟩
  apply finiteRegionTiling_shell_of_slabs hnest
  · intro i upper
    let B := shellSlab outer inner i upper
    have hwidth : B.upper i - B.lower i = 0 ∨ (cutoff : ℤ) ≤ B.upper i - B.lower i := by
      dsimp only [B]
      rw [shellSlab_normal_width]
      cases upper
      · simpa using hlower i
      · simpa using hupper i
    rcases hwidth with hzero | hlarge
    · have hempty : B.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hb := (B.mem_finsetCells_iff u).mp hu i
        omega
      change FiniteRegionTiling P B.finsetCells
      rw [hempty]
      exact FiniteRegionTiling.empty P
    · refine hfill B i hlarge (fun j _ => shellSlab_ordered hnest i upper j) ?_
      intro R j hj
      dsimp only [B]
      rw [shellSlab_transverse_width outer inner hj upper]
      split
      · exact hinner R j
      · exact houter R j

end ContinuousRectangleTilings

/-!
# Positive phase annuli with bounded collars

Round up the carrier widths on its original tile grid. Round the two
outer endpoint distances up on the common phase grid, with clearance for
the normal-band filler. Both successive shells then tile positively.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings





private theorem exists_roundUpMultiple_nat {M : ℕ} (hM : 0 < M) {x : ℤ} (hx : 0 ≤ x) :
    ∃ n : ℕ, roundUpMultiple M x = ((M * n : ℕ) : ℤ) := by
  obtain ⟨⟨z, hz⟩, hlo, _⟩ := roundUpMultiple_spec hM x
  have hp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hprod : 0 ≤ z * (M : ℤ) := by
    rw [mul_comm, ← hz]
    exact hx.trans hlo
  have hz0 := nonneg_of_mul_nonneg_left hprod hp
  refine ⟨z.toNat, ?_⟩
  rw [Nat.cast_mul, Int.toNat_of_nonneg hz0, hz]





/-- A centered carrier on one original tile grid admits a positive phase
annulus. The additional collar is bounded in terms of the palette threshold
and the common side multiple, independently of the carrier dimensions. -/
theorem VolumeGCDOne.exists_positive_phaseAnnulus_p2mProof_5184ef6cbd62 {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R : ↥P, ∀ i, (R.val i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (∀ i, C.lower i ≤ 0 ∧ 0 ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (A : HalfOpenLatticeBox d) (negative positive : Fin d → ℕ),
        let W := phaseOuterBox M negative positive
        A.lower = C.lower ∧ C.IsNestedIn A ∧ A.IsNestedIn W ∧
        (∀ i, (M : ℤ) ∣ A.upper i - A.lower i) ∧
        (∀ i, (cutoff : ℤ) ≤ A.lower i - W.lower i ∧ (cutoff : ℤ) ≤ W.upper i - A.upper i) ∧
        (∀ i, C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        FiniteRegionTiling P (W.finsetCells \ C.finsetCells) ∧
        orthantFragmentCharge P (W.finsetCells \ C.finsetCells) = -orthantFragmentCharge P C.finsetCells := by
  obtain ⟨cutoff, hfill⟩ := hV.exists_alignedShellTiling_threshold
  refine ⟨cutoff, ?_⟩
  intro C R hcenter hCdiv
  let A : HalfOpenLatticeBox d :=
    ⟨C.lower, fun i => C.lower i + roundUpMultiple M (C.upper i - C.lower i)⟩
  have hCA : C.IsNestedIn A := by
    intro i
    refine ⟨le_rfl, (hcenter i).1.trans (hcenter i).2, ?_⟩
    have h := (roundUpMultiple_spec hMpos (C.upper i - C.lower i)).2.1
    change C.upper i ≤ C.lower i + roundUpMultiple M (C.upper i - C.lower i)
    omega
  have hAwidth (i : Fin d) : (M : ℤ) ∣ A.upper i - A.lower i := by
    have he : A.upper i - A.lower i = roundUpMultiple M (C.upper i - C.lower i) := by
      dsimp only [A]
      omega
    rw [he]
    exact (roundUpMultiple_spec hMpos _).1
  have hMI (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM T i
  have hAalign (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ A.upper i - A.lower i :=
    (hMI T i).trans (hAwidth i)
  have hAC : FiniteRegionTiling P (A.finsetCells \ C.finsetCells) := by
    apply alignedSingleTileShellTiling R hCA (hAalign R) hCdiv
    · intro i
      change (R.val i : ℤ) ∣ C.lower i - C.lower i
      simp
    · intro i
      have he : A.upper i - C.upper i =
          (A.upper i - A.lower i) - (C.upper i - C.lower i) := by
        change A.upper i - C.upper i = (A.upper i - C.lower i) - (C.upper i - C.lower i)
        omega
      rw [he]
      exact dvd_sub (hAalign R i) (hCdiv i)
  let lowerTarget (i : Fin d) := (cutoff : ℤ) - A.lower i
  let upperTarget (i : Fin d) := (cutoff : ℤ) + A.upper i
  have hlowTarget (i : Fin d) : 0 ≤ lowerTarget i := by
    have h := (hcenter i).1
    change 0 ≤ (cutoff : ℤ) - C.lower i
    omega
  have hhighTarget (i : Fin d) : 0 ≤ upperTarget i :=
    add_nonneg (Int.natCast_nonneg _) ((hcenter i).2.trans (hCA i).2.2)
  choose negative hnegative using fun i => exists_roundUpMultiple_nat hMpos (hlowTarget i)
  choose positive hpositive using fun i => exists_roundUpMultiple_nat hMpos (hhighTarget i)
  let W := phaseOuterBox M negative positive
  have hWlo (i : Fin d) : W.lower i = -roundUpMultiple M (lowerTarget i) := by
    change -((M * negative i : ℕ) : ℤ) = _
    rw [hnegative i]
  have hWhi (i : Fin d) : W.upper i = roundUpMultiple M (upperTarget i) := (hpositive i).symm
  have hgap (i : Fin d) : (cutoff : ℤ) ≤ A.lower i - W.lower i ∧
      (cutoff : ℤ) ≤ W.upper i - A.upper i := by
    have hl := (roundUpMultiple_spec hMpos (lowerTarget i)).2.1
    have hu := (roundUpMultiple_spec hMpos (upperTarget i)).2.1
    dsimp only [lowerTarget, upperTarget] at hl hu
    rw [hWlo i, hWhi i]
    dsimp only [lowerTarget, upperTarget]
    constructor <;> omega
  have hAW : A.IsNestedIn W := by
    intro i
    have h := hgap i
    obtain ⟨hlo, hmid, hhi⟩ := hCA i
    refine ⟨by omega, hlo.trans (hmid.trans hhi), by omega⟩
  have hcollar (i : Fin d) : C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
      W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ) := by
    have hl := (roundUpMultiple_spec hMpos (lowerTarget i)).2.2
    have hu := (roundUpMultiple_spec hMpos (upperTarget i)).2.2
    have ha := (roundUpMultiple_spec hMpos (C.upper i - C.lower i)).2.2
    dsimp only [lowerTarget, upperTarget] at hl hu
    rw [hWlo i, hWhi i]
    dsimp only [lowerTarget, upperTarget]
    have hleft : A.lower i = C.lower i := rfl
    have hright : A.upper i = C.lower i + roundUpMultiple M (C.upper i - C.lower i) := rfl
    constructor <;> omega
  have hWalign (T : ↥P) (i : Fin d) : (T.val i : ℤ) ∣ W.upper i - W.lower i := by
    apply (hMI T i).trans
    change (M : ℤ) ∣ ((M * positive i : ℕ) : ℤ) - -((M * negative i : ℕ) : ℤ)
    simp only [Nat.cast_mul, sub_neg_eq_add]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hWA : FiniteRegionTiling P (W.finsetCells \ A.finsetCells) :=
    hfill W A hAW hWalign hAalign (fun i => Or.inr (hgap i).1) (fun i => Or.inr (hgap i).2)
  have hCsub := hCA.finsetCells_subset
  have hAsub := hAW.finsetCells_subset
  have hWC := FiniteRegionTiling.union_shells hCsub hAsub hWA hAC
  have hinv := phase_annulus_fragment_inverse R M (hM R) negative positive C.finsetCells
    (hCsub.trans hAsub)
  exact ⟨A, negative, positive, rfl, hCA, hAW, hAwidth, hgap, hcollar, hWC, hinv⟩























end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.VolumeGCDOne.exists_positive_phaseAnnulus_p2mProof_5184ef6cbd62 := @ContinuousRectangleTilings.VolumeGCDOne.exists_positive_phaseAnnulus_p2mProof_5184ef6cbd62
