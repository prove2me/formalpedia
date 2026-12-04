-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_widthFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:07:43.096046+00:00
-- url     : https://prove2.me/submissions/453b2ac5-f8a4-4c1f-94a2-71a5bb139b8a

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_b4.hex_4b.Thm_ContinuousRectangleTilings_exists_protected_sourceWindowPaletteOfClearance
import Theorems.hex_7d.hex_cd.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_primitiveExportAtWindow_four_allWidths

/-!
# Three protected source windows

Fat disjoint primitives permit at most one close neighbor on either side
of their normal interval once their protected transverse points are close.
A finite greedy choice then needs only three candidate windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}





































/-- The geometry constants are chosen from the fixed bundle parameters
before the number or the lengths of primitives are known. -/
theorem exists_fixed_sourceWindowPalette_parameters (M G size margin : ℤ)
    (hM : 0 < M) (hG : 0 ≤ G) (hsize : 0 ≤ size) (hmargin : 0 ≤ margin) :
    ∃ step R L : ℤ, M ∣ step ∧ 2 * (size + G + M) < step ∧
      2 * step + size + G + 2 * M < R ∧
      10 * (R + margin + size) < L ∧ 2 * G < L := by
  let t := 2 * (size + G + M) + 1
  have ht : 0 ≤ t := by dsimp [t]; omega
  let step := M * t
  have hle : t ≤ step := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ M by omega) ht
  have hstep : 2 * (size + G + M) < step := by
    dsimp only [t] at hle
    omega
  let R := 2 * step + size + G + 2 * M + 1
  have hR : 0 < R := by dsimp [R]; omega
  let L := 10 * (R + margin + size) + 2 * G + 1
  exact ⟨step, R, L, ⟨t, rfl⟩, hstep, by dsimp [R]; omega,
    by dsimp [L]; omega, by dsimp [L]; omega⟩

end ContinuousRectangleTilings

end

/-! A finite protected source palette for short positive normal intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}





theorem sourceWindowCandidateN_normal_eq (W : HalfOpenLatticeBox d)
    (axis normal : Fin d) (hne : axis ≠ normal) (step : ℤ) {n : ℕ} (c : Fin n) :
    (sourceWindowCandidateN W axis step c).lower normal = W.lower normal ∧
    (sourceWindowCandidateN W axis step c).upper normal = W.upper normal := by
  simp [sourceWindowCandidateN, HalfOpenLatticeBox.translate, hne.symm]

/-- A period-divisible step preserves the residue of both box endpoints
in every coordinate. -/
theorem sourceWindowCandidateN_endpoint_modEq (W : HalfOpenLatticeBox d) (axis : Fin d)
    (step M : ℤ) (hstep : M ∣ step) {n : ℕ} (c : Fin n) (k : Fin d) :
    Int.ModEq M ((sourceWindowCandidateN W axis step c).lower k) (W.lower k) ∧
      Int.ModEq M ((sourceWindowCandidateN W axis step c).upper k) (W.upper k) := by
  let v : Site d := Pi.single axis ((c.val : ℤ) * step)
  have hv : M ∣ v k := by
    by_cases hk : k = axis
    · subst k
      simp only [v, Pi.single_eq_same]
      exact dvd_mul_of_dvd_right hstep _
    · simp [v, hk]
  have hm := Int.modEq_zero_iff_dvd.mpr hv
  change Int.ModEq M (v k + W.lower k) (W.lower k) ∧
    Int.ModEq M (v k + W.upper k) (W.upper k)
  exact ⟨by simpa using hm.add (Int.ModEq.refl (W.lower k)),
    by simpa using hm.add (Int.ModEq.refl (W.upper k))⟩




end ContinuousRectangleTilings

end

/-! Protected literal ports above a prescribed transverse width. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings







theorem TwoAxisCondition.exists_primitiveExportAtWindow_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
      B.lower normal ≤ B.upper normal → ((M : ℕ) : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ ((M : ℕ) : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + ((M : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, emit⟩ := hP.exists_primitiveExportAtWindow_four_allWidths M hM
  exact ⟨max cutoff floor, hCutoff.trans_le (le_max_left _ _), le_max_right _ _, emit _ (le_max_left _ _)⟩

theorem TwoAxisCondition.exists_primitiveExport_insideChosenWindow_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (B W : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ),
      B.lower normal < B.upper normal → (M : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      W.lower normal = B.lower normal → W.upper normal = B.upper normal →
      (∀ j ≠ normal,
        (C : ℤ) ≤ W.lower j - B.lower j ∧ (M : ℤ) ∣ W.lower j - B.lower j ∧
        W.lower j - B.lower j + 2 * (C : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j ∧
        (C : ℤ) + (M : ℤ) ≤ W.upper j - W.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let axis := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        (projectedLatticeBox Q movie).IsNestedIn W ∧
        Q.lower axis = B.lower normal ∧ Q.upper axis = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_primitiveExportAtWindow_four_withFloor M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro B W normal movie start height hN hPeriod hHeight hLo hHi hW
  obtain ⟨Q, hQlo, hQhi, hTop, hOffset, hSize, hSub, hTile, hCharge⟩ :=
    build B normal movie start height (fun j => W.lower j - B.lower j) hN.le hPeriod hHeight
      (fun j hj => ⟨(hW j hj).1, (hW j hj).2.1, (hW j hj).2.2.1⟩)
  refine ⟨Q, ?_, hQlo, hQhi, hTop, hSize, hSub, hTile, hCharge⟩
  intro j
  change W.lower j ≤ Q.lower (movie.succAbove j) ∧
    Q.lower (movie.succAbove j) ≤ Q.upper (movie.succAbove j) ∧ Q.upper (movie.succAbove j) ≤ W.upper j
  by_cases h : j = normal
  · subst j
    rw [hQlo, hQhi, hLo, hHi]
    exact ⟨le_rfl, hN.le, le_rfl⟩
  · have hj : movie.succAbove j ≠ movie.succAbove normal := fun he => h (Fin.succAbove_right_injective he)
    obtain ⟨hS₁, hS₂⟩ := hSize (movie.succAbove j) hj
    have hw := (hW j h).2.2.2
    have he := hOffset j h
    have hc : (0 : ℤ) ≤ C := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩



end ContinuousRectangleTilings

end

/-! Prescribed residue-correct outlet neighborhoods for protected primitive families. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

/-- Protected output windows can start from prescribed residue-correct
baselines. This lets a collar direct its port into the extension away
from the physical footprint before the common family is separated. -/
theorem TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_widthFirst_four_p2mProof_7e3e364d9066 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (G : ℤ), 0 ≤ G →
    ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (normal : ι → Fin 3) (baseline : ι → Site 3) (movie : Fin 4) (start : ι → ℤ) (height : ι → ℕ),
    ((I : Set ι).PairwiseDisjoint fun p => (B p).cells) →
    (∀ p ∈ I, ∀ j ≠ normal p, (B p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (B p).upper j ∧ (M : ℤ) ∣ baseline p j - (B p).lower j) →
    (∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p)) →
    (∀ p ∈ I, (M : ℤ) ∣ (B p).upper (normal p) - (B p).lower (normal p)) →
    (∀ p ∈ I, 2 * C + (M : ℕ) ≤ height p) →
    ∃ Q : ι → HalfOpenLatticeBox 4,
      (∀ p ∈ I,
        let axis := movie.succAbove (normal p)
        let full := extrudedRegion movie (start p) (height p) (B p).finsetCells
        (Q p).lower axis = (B p).lower (normal p) ∧
        (Q p).upper axis = (B p).upper (normal p) ∧
        (Q p).upper movie = start p + (height p : ℤ) ∧
        (∀ j ≠ axis, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ)) ∧
        (Q p).finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ (Q p).finsetCells) ∧
        finiteRegionCharge P (Q p).finsetCells = finiteRegionCharge P full ∧
        (∀ j ≠ normal p, baseline p j ≤ (Q p).lower (movie.succAbove j) ∧
          (Q p).upper (movie.succAbove j) ≤ baseline p j + radius)) ∧
      ((I : Set ι).Pairwise fun p q => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) G) ∧
      (∀ p ∈ I, ∀ j ≠ normal p,
        (B p).lower j + G ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + G ≤ (B p).upper j) := by
  classical
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_primitiveExport_insideChosenWindow_four_withFloor M hM floor
  refine ⟨C, hC, hFloor, fun G hG => ?_⟩
  let guard := max G (C : ℤ)
  let size := (C : ℤ) + (M : ℤ)
  have hM' : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hC0 : (0 : ℤ) ≤ C := Int.natCast_nonneg _
  have hSize : 0 ≤ size := by dsimp [size]; omega
  have hGuard : 0 ≤ guard := hG.trans (le_max_left _ _)
  obtain ⟨step, _, _, hStep, hStepWide, _, _, _⟩ :=
    exists_fixed_sourceWindowPalette_parameters (M : ℤ) guard size (C : ℤ) hM' hGuard hSize hC0
  let R := ((2 * guard.toNat : ℕ) : ℤ) * step + size + guard + 2 * (M : ℤ) + 1
  have hR : ((2 * guard.toNat : ℕ) : ℤ) * step + size + guard + 2 * (M : ℤ) ≤ R := by
    dsimp only [R]
    omega
  have hStepPos : 0 < step := by omega
  have hShift : (0 : ℤ) ≤ ((2 * guard.toNat : ℕ) : ℤ) * step :=
    mul_nonneg (Int.natCast_nonneg _) hStepPos.le
  have hRpos : 0 < R := by dsimp only [R]; omega
  refine ⟨R, hRpos, ?_⟩
  intro ι I B normal baseline movie start height hDis hBase hNormalPos hPeriod hTime
  let axis (p : ι) : Fin 3 := if normal p = 0 then 1 else 0
  let W₀ (p : ι) : HalfOpenLatticeBox 3 :=
    ⟨fun j => if j = normal p then (B p).lower j else baseline p j,
      fun j => if j = normal p then (B p).upper j else baseline p j + size⟩
  have hAxis (p : ι) (_ : p ∈ I) : axis p ≠ normal p := by
    by_cases h : normal p = 0
    · simp [axis, h]
    · intro he
      exact h (by simpa [axis, h] using he.symm)
  have hBaseline (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (B p).lower j + R ≤ baseline p j ∧ baseline p j + R < (B p).upper j :=
    ⟨(hBase p hp j hj).1, (hBase p hp j hj).2.1⟩
  have hNormal (p : ι) (_ : p ∈ I) :
      (B p).lower (normal p) ≤ (W₀ p).lower (normal p) ∧
        (W₀ p).upper (normal p) ≤ (B p).upper (normal p) := by simp [W₀]
  have hEnvelope (p : ι) (_ : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      baseline p j - (M : ℤ) ≤ (W₀ p).lower j ∧ (W₀ p).upper j ≤ baseline p j + size + (M : ℤ) ∧
        (W₀ p).upper j - (W₀ p).lower j ≤ size := by
    simp only [W₀, if_neg hj]
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨choice, hProtected, hClear⟩ := exists_protected_sourceWindowPaletteOfClearance I B W₀ normal axis baseline
    guard R step size (M : ℤ) hGuard hSize hM'.le hStepWide hR hDis hNormalPos hBaseline
    hAxis hNormal hEnvelope
  let W (p : ι) := sourceWindowCandidateN (W₀ p) (axis p) step (choice p)
  have hEnds (p : ι) (hp : p ∈ I) :
      (W p).lower (normal p) = (B p).lower (normal p) ∧
        (W p).upper (normal p) = (B p).upper (normal p) := by
    simpa only [W, W₀, if_true] using sourceWindowCandidateN_normal_eq (W₀ p) (axis p) (normal p)
      (hAxis p hp) step (choice p)
  have hW (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (C : ℤ) ≤ (W p).lower j - (B p).lower j ∧
      (M : ℤ) ∣ (W p).lower j - (B p).lower j := by
    have hP := hProtected p hp j
    change (B p).lower j + (if j = normal p then 0 else guard) ≤ (W p).lower j ∧ _ at hP
    rw [if_neg hj] at hP
    have hG : (C : ℤ) ≤ guard := le_max_right _ _
    refine ⟨by omega, ?_⟩
    have c₀ : (W₀ p).lower j ≡ (B p).lower j [ZMOD (M : ℤ)] := by
      change (if j = normal p then _ else baseline p j) ≡ _ [ZMOD (M : ℤ)]
      rw [if_neg hj]
      exact (Int.modEq_iff_dvd.mpr (hBase p hp j hj).2.2).symm
    have eqP := (sourceWindowCandidateN_endpoint_modEq (W₀ p) (axis p) step (M : ℤ) hStep (choice p) j).1
    exact Int.modEq_iff_dvd.mp (eqP.trans c₀).symm
  have winWidth (p : ι) (j : Fin 3) (h : j ≠ normal p) :
      (W p).upper j - (W p).lower j = size := by
    have h₁ : (W₀ p).upper j = baseline p j + size := if_neg h
    have h₂ : (W₀ p).lower j = baseline p j := if_neg h
    simp only [W, sourceWindowCandidateN, HalfOpenLatticeBox.translate, Pi.add_apply, h₁, h₂]
    change _ + (baseline p j + size) - (_ + baseline p j) = size
    ring
  have tailGap (p : ι) (hp : p ∈ I) (j : Fin 3) (hj : j ≠ normal p) :
      (W p).lower j - (B p).lower j + 2 * (C : ℤ) + (M : ℤ) ≤ (B p).upper j - (B p).lower j := by
    have h := hProtected p hp j
    change _ ∧ (W p).upper j + (if j = normal p then 0 else guard) ≤ (B p).upper j at h
    rw [if_neg hj] at h
    have hw := winWidth p j hj
    have hc : (C : ℤ) ≤ guard := le_max_right _ _
    dsimp only [size] at hw
    omega
  have every (p : ι) (hp : p ∈ I) := build (B p) (W p) (normal p) movie (start p) (height p)
    (hNormalPos p hp) (hPeriod p hp) (hTime p hp)
    (hEnds p hp).1 (hEnds p hp).2
    (fun j hj => ⟨(hW p hp j hj).1, (hW p hp j hj).2, tailGap p hp j hj, (winWidth p j hj).ge⟩)
  choose localPort hLocal using every
  let Q (p : ι) : HalfOpenLatticeBox 4 := if hp : p ∈ I then localPort p hp else ⟨0, 0⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro p hp
    have hRead : Q p = localPort p hp := dif_pos hp
    rw [hRead]
    have h := (hLocal p hp).2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, ?_⟩
    intro j hj
    have hInside := (hLocal p hp).1 j
    let shift := (Pi.single (axis p) (((choice p).val : ℤ) * step) : Site 3) j
    have hCmax : ((choice p).val : ℤ) ≤ ((2 * guard.toNat : ℕ) : ℤ) := by
      have h := (choice p).isLt
      exact Int.ofNat_le.mpr (by omega)
    have hShiftRange : 0 ≤ shift ∧ shift ≤ ((2 * guard.toNat : ℕ) : ℤ) * step := by
      by_cases h : j = axis p
      · change 0 ≤ (Pi.single (axis p) (((choice p).val : ℤ) * step) : Site 3) j ∧
          (Pi.single (axis p) (((choice p).val : ℤ) * step) : Site 3) j ≤ _
        rw [h, Pi.single_eq_same]
        exact ⟨mul_nonneg (Int.natCast_nonneg _) hStepPos.le,
          mul_le_mul_of_nonneg_right hCmax hStepPos.le⟩
      · simpa [shift, h] using hShift
    have hWlo : (W p).lower j = shift + baseline p j := by
      simp only [W, W₀, sourceWindowCandidateN, HalfOpenLatticeBox.translate, Pi.add_apply, if_neg hj, shift]
    have hWhi : (W p).upper j = shift + (baseline p j + size) := by
      simp only [W, W₀, sourceWindowCandidateN, HalfOpenLatticeBox.translate, Pi.add_apply, if_neg hj, shift]
    change (W p).lower j ≤ (localPort p hp).lower (movie.succAbove j) ∧
      (localPort p hp).lower (movie.succAbove j) ≤ (localPort p hp).upper (movie.succAbove j) ∧
      (localPort p hp).upper (movie.succAbove j) ≤ (W p).upper j at hInside
    rw [hWlo, hWhi] at hInside
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hne
    have hpR : Q p = localPort p hp := dif_pos hp
    have hqR : Q q = localPort q hq := dif_pos hq
    have hP : (projectedLatticeBox (Q p) movie).IsNestedIn (W p) := by
      rw [hpR]
      exact (hLocal p hp).1
    have hQ : (projectedLatticeBox (Q q) movie).IsNestedIn (W q) := by
      rw [hqR]
      exact (hLocal q hq).1
    obtain ⟨j, hj⟩ := hClear p hp q hq hne
    change (W p).upper j + guard ≤ (W q).lower j ∨ (W q).upper j + guard ≤ (W p).lower j at hj
    have hG' : G ≤ guard := le_max_left _ _
    have hL₁ := hP j
    have hL₂ := hQ j
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  · intro p hp j hj
    have hRead : Q p = localPort p hp := dif_pos hp
    rw [hRead]
    have hw := hProtected p hp j
    change (B p).lower j + (if j = normal p then 0 else guard) ≤ (W p).lower j ∧
      (W p).upper j + (if j = normal p then 0 else guard) ≤ (B p).upper j at hw
    rw [if_neg hj] at hw
    have hPort := (hLocal p hp).1 j
    change (W p).lower j ≤ (localPort p hp).lower (movie.succAbove j) ∧
      (localPort p hp).lower (movie.succAbove j) ≤ (localPort p hp).upper (movie.succAbove j) ∧
      (localPort p hp).upper (movie.succAbove j) ≤ (W p).upper j at hPort
    have hG' : G ≤ guard := le_max_left _ _
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_widthFirst_four_p2mProof_7e3e364d9066 := @ContinuousRectangleTilings.TwoAxisCondition.exists_protectedPrimitiveExports_at_baselines_widthFirst_four_p2mProof_7e3e364d9066
