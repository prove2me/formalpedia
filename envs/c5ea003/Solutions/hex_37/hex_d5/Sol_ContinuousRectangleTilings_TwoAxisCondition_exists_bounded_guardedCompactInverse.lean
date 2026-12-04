-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_bounded_guardedCompactInverse
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:24:32.154615+00:00
-- url     : https://prove2.me/submissions/f1809205-0b14-483c-92c5-219af616a2d2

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
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_88.hex_13.Thm_ContinuousRectangleTilings_exists_exact_centered_mesh
import Theorems.hex_4f.hex_ff.Thm_ContinuousRectangleTilings_stretchedGuardedShell_inverse
import Theorems.hex_b6.hex_11.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_guardedCompactShell

/-!
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings







private theorem residue_representative (M : ℕ) (hM : 0 < M) (g h : ℤ) :
    ∃ k, g ≤ k ∧ k < g + (M : ℤ) ∧ Int.ModEq (M : ℤ) k h := by
  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine ⟨g + (h - g) % (M : ℤ), ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ hMi.ne')
  · have he := Int.emod_lt_of_pos (h - g) hMi
    omega
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨(h - g) / (M : ℤ), ?_⟩
    have he := Int.emod_add_mul_ediv (h - g) (M : ℤ)
    omega

/-- Both positive depths reduce to a finite interval of residue
representatives. The resulting mesh recovers the original depths exactly,
has every unit width at least the baseline, and preserves the phase. -/
theorem exists_bounded_representative_mesh (M : ℕ) (hM : 0 < M)
    (a g L R : ℤ) (ha : 0 < a) (hg : 0 < g)
    (hmod : Int.ModEq (M : ℤ) a 1)
    (hL : a * (g + (M : ℤ)) ≤ L) (hR : a * (g + (M : ℤ)) ≤ R) :
    ∃ l r, g ≤ l ∧ l < g + (M : ℤ) ∧ g ≤ r ∧ r < g + (M : ℤ) ∧
      Int.ModEq (M : ℤ) l L ∧ Int.ModEq (M : ℤ) r R ∧
      ∃ φ : ℤ → ℤ, AdmissibleChargeMesh M φ ∧ StrictMono φ ∧
        (∀ t, a ≤ φ (t + 1) - φ t) ∧ φ 0 = 0 ∧ φ (-l) = -L ∧ φ r = R ∧
        (∀ t ≤ -l, φ (-l) - φ t = a * (-l - t)) ∧
        (∀ t ≥ r, φ t - φ r = a * (t - r)) := by
  obtain ⟨l, hlg, hlM, hls⟩ := residue_representative M hM g L
  obtain ⟨r, hrg, hrM, hrs⟩ := residue_representative M hM g R
  refine ⟨l, r, hlg, hlM, hrg, hrM, hls, hrs, ?_⟩
  exact exists_exact_centered_mesh M a l r L R ha hmod (hg.le.trans hlg) (hg.le.trans hrg)
    ((mul_le_mul_of_nonneg_left hlM.le ha.le).trans hL)
    ((mul_le_mul_of_nonneg_left hrM.le ha.le).trans hR) hls hrs (by omega) (by omega)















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



















private theorem exists_guardedIntervalMesh (M : ℕ) (hM : 0 < M)
    (a g s t : ℤ) (ha : 0 < a) (hg : 0 < g) (haM : Int.ModEq (M : ℤ) a 1)
    (hw : a * (g + (M : ℤ)) ≤ t - s)
    (hc : s < 0 → 0 < t → a * (g + (M : ℤ)) ≤ -s ∧ a * (g + (M : ℤ)) ≤ t) :
    Nonempty (GuardedIntervalMesh M a g s t) := by
  let depth := a * (g + (M : ℤ))
  have hdepth : 0 < depth := mul_pos ha (add_pos_of_pos_of_nonneg hg (Int.natCast_nonneg _))
  let L := if 0 ≤ s then depth else if t ≤ 0 then t-s else -s
  let R := if t ≤ 0 then depth else if 0 ≤ s then t-s else t
  have hL : depth ≤ L := by
    dsimp only [L]
    split
    · rfl
    · rename_i hs
      split
      · exact hw
      · rename_i ht
        exact (hc (by omega) (by omega)).1
  have hR : depth ≤ R := by
    dsimp only [R]
    split
    · rfl
    · rename_i ht
      split
      · exact hw
      · rename_i hs
        exact (hc (by omega) (by omega)).2
  obtain ⟨l, r, hl, hliml, hr, hlimr, hresl, hresr, ψ, hψmod, hψmono, hψw, hψ0,
    hψl, hψr, hψleft, hψright⟩ :=
    exists_bounded_representative_mesh M hM a g L R ha hg haM hL hR
  let lo := if 0 ≤ s then 0 else -l
  let hi := if t ≤ 0 then 0 else r
  let offset := if 0 ≤ s then s else if t ≤ 0 then t else 0
  let φ (k : ℤ) := ψ k + offset
  have hφ0 : φ 0 = offset := by simp [φ, hψ0]
  have hLower : φ lo = s := by
    by_cases hs : 0 ≤ s
    · simp [lo, offset, φ, hs, hψ0]
    · by_cases ht : t ≤ 0
      · simp [lo, offset, φ, hs, ht, L, hψl]
      · simp [lo, offset, φ, hs, ht, L, hψl]
  have hUpper : φ hi = t := by
    by_cases hs : 0 ≤ s
    · have ht : ¬ t ≤ 0 := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
      simp [hi, offset, φ, hs, ht, R, hψr]
    · by_cases ht : t ≤ 0
      · simp [hi, offset, φ, hs, ht, hψ0]
      · simp [hi, offset, φ, hs, ht, R, hψr]
  have hφdiff (x y : ℤ) : φ x - φ y = ψ x - ψ y := by dsimp only [φ]; ring
  have hφwide (k : ℤ) : a ≤ φ (k+1) - φ k := by rw [hφdiff]; exact hψw k
  have hφmod : AdmissibleChargeMesh M φ := by
    intro k
    rw [hφdiff]
    exact hψmod k
  have hφmono : StrictMono φ := fun _ _ h => by
    have hh := hψmono h
    dsimp only [φ]
    omega
  have hord : lo < hi := hφmono.lt_iff_lt.mp (by
    rw [hLower, hUpper]
    change 0 < a * (g + (M : ℤ)) at hdepth
    omega)
  have hres : Int.ModEq (M : ℤ) (hi - lo) (t - s) := by
    by_cases hs : 0 ≤ s
    · have ht : ¬ t ≤ 0 := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
      simpa [lo, hi, R, hs, ht] using hresr
    · by_cases ht : t ≤ 0
      · simpa [lo, hi, L, hs, ht] using hresl
      · simpa [lo, hi, L, R, hs, ht, sub_eq_add_neg] using hresr.add hresl
  refine ⟨⟨lo, hi, φ, hord, ?_, ?_, hres, hLower, hUpper, hφmod, hφmono, hφwide,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hm := Int.natCast_nonneg M
    dsimp only [lo, hi]
    constructor <;> split <;> omega
  · have htpos : s < t := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
    by_cases hs : 0 ≤ s
    · have ht : ¬ t ≤ 0 := by omega
      simpa [lo, hi, hs, ht] using hr
    · by_cases ht : t ≤ 0
      · simpa [lo, hi, hs, ht] using hl
      · simp [lo, hi, hs, ht]
        omega
  · intro hs
    simp [lo, offset, hφ0, hs]
  · intro ht
    have hs : ¬ 0 ≤ s := by change 0 < a * (g + (M : ℤ)) at hdepth; omega
    simp [hi, offset, hφ0, hs, ht]
  · intro hs ht
    have hs' : ¬ 0 ≤ s := by omega
    have ht' : ¬ t ≤ 0 := by omega
    simp [lo, hi, offset, hφ0, hs', ht']
    constructor <;> omega
  · intro k hk hstay
    by_cases hs : 0 ≤ s
    · have he : k = lo := le_antisymm hk (hstay hs)
      simp [he, hLower]
    · have hlo : lo = -l := if_neg hs
      rw [← hLower, hφdiff, hlo]
      exact hψleft _ (hk.trans_eq hlo)
  · intro k hk hstay
    by_cases ht : t ≤ 0
    · have he : k = hi := le_antisymm (hstay ht) hk
      simp [he, hUpper]
    · have hhi : hi = r := if_neg ht
      rw [← hUpper, hφdiff, hhi]
      exact hψright _ (hhi.symm.trans_le hk)

private theorem positive_mesh_endpoint_fat {f : ℤ → ℤ} {a k : ℤ}
    (hMono : StrictMono f) (hWide : a ≤ f 1 - f 0) (hk : 0 ≤ k)
    (hzero : 0 ≤ f 0) (hfat : f 0 ≠ 0 → a ≤ f 0) (hne : f k ≠ 0) :
    a ≤ |f k| := by
  have hn := hzero.trans (hMono.monotone hk)
  rw [abs_of_nonneg hn]
  by_cases hz : f 0 = 0
  · have h1 : 1 ≤ k := by
      by_contra! h
      have he : k = 0 := by omega
      exact hne (he ▸ hz)
    have he := hMono.monotone h1
    omega
  · exact (hfat hz).trans (hMono.monotone hk)

private theorem negative_mesh_endpoint_fat {f : ℤ → ℤ} {a k : ℤ}
    (hMono : StrictMono f) (hWide : a ≤ f 0 - f (-1)) (hk : k ≤ 0)
    (hzero : f 0 ≤ 0) (hfat : f 0 ≠ 0 → a ≤ -f 0) (hne : f k ≠ 0) :
    a ≤ |f k| := by
  have hn := (hMono.monotone hk).trans hzero
  rw [abs_of_nonpos hn]
  by_cases hz : f 0 = 0
  · have h1 : k ≤ -1 := by
      by_contra! h
      have he : k = 0 := by omega
      exact hne (he ▸ hz)
    have he := hMono.monotone h1
    omega
  · have he := hMono.monotone hk
    have hf := hfat hz
    omega

/-- A sufficiently deep carrier with any missed cut admits a bounded
positive fat inverse of its complete sixteen-entry charge vector. -/
theorem TwoAxisCondition.exists_bounded_guardedCompactInverse_p2mProof_8c19d906a3d0 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin 4)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P), ¬ C.CrossesZero j →
      (∀ i, depth ≤ C.upper i - C.lower i ∧
        (C.CrossesZero i → depth ≤ -C.lower i ∧ depth ≤ C.upper i) ∧
        (C.lower i ≠ 0 → a ≤ |C.lower i|) ∧ (C.upper i ≠ 0 → a ≤ |C.upper i|)) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (W : HalfOpenLatticeBox 4) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox 4),
        C.IsNestedIn W ∧ C.GuardsMissedCuts W ∧ W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
        T.card ≤ bound ∧ (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
        T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
        (∀ D ∈ T, (B D).IsNestedIn W ∧ ¬ (B D).CrossesZero j ∧
          ∀ i, a ≤ (B D).upper i - (B D).lower i ∧
            ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i) ∧
            ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
            ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
        ∀ σ, (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
          -orthantFragmentCharge P C.finsetCells σ := by
  classical
  obtain ⟨cutoff, hshell⟩ := hP.exists_guardedCompactShell M hMpos hM j
  let g : ℤ := (cutoff : ℤ) + 1
  let depth := a * (g + (M : ℤ))
  let collar := a * ((cutoff : ℤ) + 2 * (M : ℤ))
  let cap := 2 * cutoff + 3 * M + 2
  have hM' : (0 : ℤ) < M := by exact_mod_cast hMpos
  have hg : 0 < g := by dsimp only [g]; positivity
  have hd : a ≤ depth := by
    have h : (1 : ℤ) ≤ g + (M : ℤ) := by omega
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h ha.le
  have hCol : 0 < collar := by dsimp only [collar]; positivity
  refine ⟨depth, (latticeCube 4 cap).card, collar, hd, hCol, ?_⟩
  intro C R hj hFat hDiv
  have hmesh (i : Fin 4) :=
    exists_guardedIntervalMesh M hMpos a g (C.lower i) (C.upper i) ha hg haM (hFat i).1
      (fun hlo hhi => (hFat i).2.1 ⟨hlo, hhi⟩)
  let ψ (i : Fin 4) := Classical.choice (hmesh i)
  let C₀ : HalfOpenLatticeBox 4 := ⟨fun i => (ψ i).lo, fun i => (ψ i).hi⟩
  let φ (i : Fin 4) := (ψ i).f
  have hCC : stretchedLatticeBox φ C₀ = C := by
    apply HalfOpenLatticeBox.ext
    · exact funext (fun i => (ψ i).left_eq)
    · exact funext (fun i => (ψ i).right_eq)
  have hCross (i : Fin 4) : C.CrossesZero i ↔ C₀.CrossesZero i := by
    constructor
    · intro hi
      have h := (ψ i).crosses hi.1 hi.2
      exact ⟨h.1, h.2.1⟩
    · intro hi
      constructor
      · by_contra! h
        exact (ne_of_lt hi.1) ((ψ i).positive h).1
      · by_contra! h
        exact (ne_of_gt hi.2) ((ψ i).negative h).1
  have hDiv₀ (i : Fin 4) : (R.val i : ℤ) ∣ C₀.upper i - C₀.lower i := by
    have hm : (R.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM R.val R.property i
    have hh := dvd_sub (hDiv i) (hm.trans (ψ i).residues.dvd)
    change (R.val i : ℤ) ∣ C.upper i - C.lower i - (C.upper i - C.lower i - ((ψ i).hi - (ψ i).lo)) at hh
    convert hh using 1
    change (ψ i).hi - (ψ i).lo = _
    ring
  obtain ⟨W₀, hNest₀, hGuard₀, hJlo, hJhi, hCollar₀, hPhase₀, hTile, _⟩ :=
    hshell C₀ R (fun i => (ψ i).ordered.le) (by
      have hw := (ψ j).width
      change (cutoff : ℤ) ≤ (ψ j).hi - (ψ j).lo
      dsimp only [g] at hw
      omega) (fun h => hj ((hCross j).mpr h)) hDiv₀
  let W := stretchedLatticeBox φ W₀
  have hWlo (i : Fin 4) : (0 : ℤ) ≤ C.lower i → 0 ≤ W₀.lower i := fun h =>
    (hGuard₀ i).1 (by rw [show C₀.lower i = (ψ i).lo from rfl, ((ψ i).positive h).1])
  have hWhi (i : Fin 4) : C.upper i ≤ 0 → W₀.upper i ≤ 0 := fun h =>
    (hGuard₀ i).2 (by rw [show C₀.upper i = (ψ i).hi from rfl, ((ψ i).negative h).1])
  have hGuard : C.GuardsMissedCuts W := by
    intro i
    constructor
    · intro h
      have hm := (ψ i).mono.monotone (hWlo i h)
      rw [((ψ i).positive h).2] at hm
      exact h.trans hm
    · intro h
      have hm := (ψ i).mono.monotone (hWhi i h)
      rw [((ψ i).negative h).2] at hm
      exact hm.trans h
  have hActualNest : C.IsNestedIn W := by
    rw [← hCC]
    intro i
    exact ⟨(ψ i).mono.monotone (hNest₀ i).1, (ψ i).mono.monotone (hNest₀ i).2.1,
      (ψ i).mono.monotone (hNest₀ i).2.2⟩
  have hActualCollar (i : Fin 4) : C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar := by
    have hl := (ψ i).left_collar (W₀.lower i) (hNest₀ i).1 (fun h => by
      rw [((ψ i).positive h).1]
      exact hWlo i h)
    have hu := (ψ i).right_collar (W₀.upper i) (hNest₀ i).2.2 (fun h => by
      rw [((ψ i).negative h).1]
      exact hWhi i h)
    have hh := hCollar₀ i
    change C.lower i - (ψ i).f (W₀.lower i) < collar ∧ (ψ i).f (W₀.upper i) - C.upper i < collar
    rw [hl, hu]
    exact ⟨mul_lt_mul_of_pos_left hh.1 ha, mul_lt_mul_of_pos_left hh.2 ha⟩
  have hCube : W₀.finsetCells ⊆ latticeCube 4 cap := by
    intro u hu
    apply (mem_latticeCube u).mpr
    intro i
    have hh := (W₀.mem_finsetCells_iff _).mp hu i
    have hb := (ψ i).bounded
    have hc := hCollar₀ i
    change (ψ i).lo - W₀.lower i < (cutoff : ℤ) + 2 * (M : ℤ) ∧
      W₀.upper i - (ψ i).hi < (cutoff : ℤ) + 2 * (M : ℤ) at hc
    rw [abs_le]
    dsimp only [cap, g] at hb ⊢
    constructor <;> omega
  have hMeshFat (i : Fin 4) (k : ℤ) (hkL : W₀.lower i ≤ k) (hkU : k ≤ W₀.upper i)
      (hk : φ i k ≠ 0) : a ≤ |φ i k| := by
    have hp : a ≤ (ψ i).f 1 - (ψ i).f 0 := by simpa using (ψ i).increment 0
    have hn : a ≤ (ψ i).f 0 - (ψ i).f (-1) := by
      simpa using (ψ i).increment (-1)
    by_cases hcl : 0 ≤ C.lower i
    · have h0 := ((ψ i).positive hcl).2
      apply positive_mesh_endpoint_fat (ψ i).mono hp ((hWlo i hcl).trans hkL)
        (h0.symm ▸ hcl) _ hk
      rw [h0]
      simpa only [abs_of_nonneg hcl] using (hFat i).2.2.1
    · by_cases hcu : C.upper i ≤ 0
      · have h0 := ((ψ i).negative hcu).2
        apply negative_mesh_endpoint_fat (ψ i).mono hn (hkU.trans (hWhi i hcu))
          (h0.symm ▸ hcu) _ hk
        rw [h0]
        simpa only [abs_of_nonpos hcu] using (hFat i).2.2.2
      · have h0 : φ i 0 = 0 := ((ψ i).crosses (lt_of_not_ge hcl) (lt_of_not_ge hcu)).2.2
        rcases le_total 0 k with h | h
        · exact positive_mesh_endpoint_fat (ψ i).mono hp h (by rw [h0]) (by simp [h0]) hk
        · exact negative_mesh_endpoint_fat (ψ i).mono hn h (by rw [h0]) (by simp [h0]) hk
  have hCross' (i : Fin 4) : (stretchedLatticeBox φ C₀).CrossesZero i ↔ C₀.CrossesZero i := by
    rw [hCC]
    exact hCross i
  have hGuard' : (stretchedLatticeBox φ C₀).GuardsMissedCuts (stretchedLatticeBox φ W₀) := by
    rwa [hCC]
  obtain ⟨T, hTcard, hDisj, hCover, hBoxes, hInv⟩ :=
    stretchedGuardedShell_inverse hP M hM a C₀ W₀ hNest₀ j (fun h => hj ((hCross j).mpr h))
      hPhase₀ φ (fun i => (ψ i).admissible) (fun i => (ψ i).mono) (fun i => (ψ i).increment)
      hCross' (fun i h => by
        have h' := (hCross i).mpr h
        exact ((ψ i).crosses h'.1 h'.2).2.2) hGuard' hMeshFat hTile
  have hWJlo : W.lower j = C.lower j := (congrArg (φ j) hJlo).trans (ψ j).left_eq
  have hWJhi : W.upper j = C.upper j := (congrArg (φ j) hJhi).trans (ψ j).right_eq
  rw [hCC] at hCover hInv
  exact ⟨W, T, _, hActualNest, hGuard, hWJlo, hWJhi, hActualCollar,
    hTcard.trans (Finset.card_le_card hCube), hDisj, hCover, hBoxes, hInv⟩





















end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_bounded_guardedCompactInverse_p2mProof_8c19d906a3d0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_bounded_guardedCompactInverse_p2mProof_8c19d906a3d0
