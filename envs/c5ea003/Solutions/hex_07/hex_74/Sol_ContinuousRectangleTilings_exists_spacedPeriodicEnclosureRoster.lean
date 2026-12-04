-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_spacedPeriodicEnclosureRoster
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:26:59.187161+00:00
-- url     : https://prove2.me/submissions/7c26b1f5-364d-4478-aa1e-cafb3c8eca75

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
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Choose a whole finite family of residue-correct cuts while retaining
prescribed levels and keeping every new pair apart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_separatedPeriodicCutRoster {ι : Type} (I : Finset ι) (fixed : Finset ℤ)
    (start residue : ι → ℤ) (budget M gap : ℕ) (hCount : fixed.card + I.card ≤ budget) (hM : 0 < M) :
    ∃ cut : ι → ℤ,
      (∀ p ∈ I, start p ≤ cut p ∧ cut p < start p + (endpointAvoidanceWidth budget M gap : ℤ) ∧
        cut p ≡ residue p [ZMOD (M : ℤ)]) ∧
      (∀ p ∈ I, ∀ z ∈ fixed, (gap : ℤ) < |cut p - z|) ∧
      ((I : Set ι).Pairwise fun p q => (gap : ℤ) < |cut p - cut q|) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨start, by simp, by simp, by simp⟩
  | insert p tail hpTail ih =>
      have hTailCount : fixed.card + tail.card ≤ budget :=
        (Nat.add_le_add_left (Finset.card_le_card (Finset.subset_insert _ _)) _).trans hCount
      obtain ⟨old, hOld, hFixed, hPairs⟩ := ih hTailCount
      let levels := fixed ∪ tail.image old
      have hLevels : levels.card ≤ budget :=
        (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans hTailCount)
      obtain ⟨z, hzStart, hzEnd, hzPhase, hzClear⟩ :=
        exists_residueCorrect_avoiding_endpoints levels budget M gap (start p) (residue p) hLevels hM
      let cut (q : ι) := if q = p then z else old q
      have hNew : cut p = z := if_pos rfl
      have hUnchanged (q : ι) (hq : q ∈ tail) : cut q = old q := by
        have hne : q ≠ p := fun he => hpTail (he ▸ hq)
        exact if_neg hne
      refine ⟨cut, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with hq | hq
        · subst q
          rw [hNew]
          exact ⟨hzStart, hzEnd, hzPhase⟩
        · rw [hUnchanged q hq]
          exact hOld q hq
      · intro q hq x hx
        rcases Finset.mem_insert.mp hq with hq | hq
        · subst q
          rw [hNew]
          exact hzClear x (Finset.mem_union_left _ hx)
        · rw [hUnchanged q hq]
          exact hFixed q hq x hx
      · intro q hq r hr hne
        rcases Finset.mem_insert.mp hq with hq | hq <;> rcases Finset.mem_insert.mp hr with hr | hr
        · exact (hne (hq.trans hr.symm)).elim
        · subst q
          rw [hNew, hUnchanged r hr]
          exact hzClear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem old hr))
        · subst r
          rw [hNew, hUnchanged q hq, abs_sub_comm]
          exact hzClear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem old hq))
        · rw [hUnchanged q hq, hUnchanged r hr]
          exact hPairs hq hr hne

end ContinuousRectangleTilings

end

/-! Phase-preserving asymmetric collars with a common spaced roster of
outer endpoints. Every inner body remains literal. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings



/-- Only the wall padding and its roster search consume physical room.
The original inner box's widths and all edge residues stay fixed. -/
theorem exists_spacedPeriodicEnclosureRoster_p2mProof_2782b1725bf4 {ι : Type} (I : Finset ι)
    (B : HalfOpenLatticeBox 3) (X : ι → HalfOpenLatticeBox 3)
    (fixed : Fin 3 → Finset ℤ) (M margin spacing budget : ℕ) (hM : 0 < M)
    (hCount : ∀ j, (fixed j).card + 2 * I.card ≤ budget)
    (hFixedGap : ∀ j, ∀ x ∈ fixed j, ∀ y ∈ fixed j, x < y → (spacing : ℤ) ≤ y - x)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hInner : ∀ p ∈ I, (X p).IsNestedIn B)
    (hRoom : ∀ p ∈ I, ∀ j,
      let reach := margin + endpointAvoidanceWidth budget M spacing
      ((X p).lower j = B.lower j ∨ (reach : ℤ) ≤ (X p).lower j - B.lower j) ∧
      ((X p).upper j = B.upper j ∨ (reach : ℤ) ≤ B.upper j - (X p).upper j)) :
    Nonempty (SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget) := by
  classical
  let search := endpointAvoidanceWidth budget M spacing
  let reach := margin + search
  let keys (j : Fin 3) := (I.product (Finset.univ : Finset Bool)).filter fun p =>
    if p.2 then (X p.1).upper j ≠ B.upper j else (X p.1).lower j ≠ B.lower j
  let start (j : Fin 3) (p : ι × Bool) :=
    if p.2 then (X p.1).upper j + (margin : ℤ) else (X p.1).lower j - (reach : ℤ)
  let residue (j : Fin 3) (p : ι × Bool) := if p.2 then (X p.1).upper j else (X p.1).lower j
  have hKeys (j : Fin 3) : (fixed j).card + (keys j).card ≤ budget := by
    refine (Nat.add_le_add_left (Finset.card_filter_le _ _) _).trans ?_
    simpa [Nat.mul_comm] using hCount j
  have hRoster (j : Fin 3) := exists_separatedPeriodicCutRoster (keys j) (fixed j)
    (start j) (residue j) budget M spacing (hKeys j) hM
  choose cut hCut hKeep hApart using hRoster
  let lo (p : ι) (j : Fin 3) := if (X p).lower j = B.lower j then B.lower j else cut j (p, false)
  let hi (p : ι) (j : Fin 3) := if (X p).upper j = B.upper j then B.upper j else cut j (p, true)
  let box (p : ι) : HalfOpenLatticeBox 3 := ⟨lo p, hi p⟩
  let levels (j : Fin 3) := fixed j ∪ (keys j).image (cut j)
  have hLoKey (p : ι) (hp : p ∈ I) (j : Fin 3) (he : (X p).lower j ≠ B.lower j) :
      (p, false) ∈ keys j := by
    simp [keys, hp, he]
  have hHiKey (p : ι) (hp : p ∈ I) (j : Fin 3) (he : (X p).upper j ≠ B.upper j) :
      (p, true) ∈ keys j := by
    simp [keys, hp, he]
  have hLo (p : ι) (hp : p ∈ I) (j : Fin 3) :
      B.lower j ≤ lo p j ∧ lo p j ≤ (X p).lower j ∧ (X p).lower j - lo p j ≤ (reach : ℤ) ∧
      (lo p j = B.lower j ∧ (X p).lower j = B.lower j ∨
        (margin : ℤ) ≤ (X p).lower j - lo p j ∧ (M : ℤ) ∣ (X p).lower j - lo p j) := by
    by_cases he : (X p).lower j = B.lower j
    · simp [lo, he]
    · obtain ⟨hl, hu, hmod⟩ := hCut j (p, false) (hLoKey p hp j he)
      have room : (reach : ℤ) ≤ (X p).lower j - B.lower j := (hRoom p hp j).1.resolve_left he
      simp only [lo, if_neg he]
      change (X p).lower j - (reach : ℤ) ≤ cut j (p, false) at hl
      change cut j (p, false) < (X p).lower j - (reach : ℤ) + (search : ℤ) at hu
      change cut j (p, false) ≡ (X p).lower j [ZMOD (M : ℤ)] at hmod
      have hR : (reach : ℤ) = (margin : ℤ) + (search : ℤ) := Nat.cast_add _ _
      exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, Int.modEq_iff_dvd.mp hmod⟩⟩
  have hHi (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (X p).upper j ≤ hi p j ∧ hi p j ≤ B.upper j ∧ hi p j - (X p).upper j ≤ (reach : ℤ) ∧
      (hi p j = B.upper j ∧ (X p).upper j = B.upper j ∨
        (margin : ℤ) ≤ hi p j - (X p).upper j ∧ (M : ℤ) ∣ hi p j - (X p).upper j) := by
    by_cases he : (X p).upper j = B.upper j
    · simp [hi, he]
    · obtain ⟨hl, hu, hmod⟩ := hCut j (p, true) (hHiKey p hp j he)
      have room : (reach : ℤ) ≤ B.upper j - (X p).upper j := (hRoom p hp j).2.resolve_left he
      simp only [hi, if_neg he]
      change (X p).upper j + (margin : ℤ) ≤ cut j (p, true) at hl
      change cut j (p, true) < (X p).upper j + (margin : ℤ) + (search : ℤ) at hu
      change cut j (p, true) ≡ (X p).upper j [ZMOD (M : ℤ)] at hmod
      have hR : (reach : ℤ) = (margin : ℤ) + (search : ℤ) := Nat.cast_add _ _
      exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, Int.modEq_iff_dvd.mp hmod.symm⟩⟩
  refine ⟨{ outer := box
            levels := levels
            keep_fixed := fun j => Finset.subset_union_left
            level_count := fun j => (Finset.card_union_le _ _).trans
              ((Nat.add_le_add_left Finset.card_image_le _).trans (hKeys j))
            spaced := ?_
            enclosed := ?_
            endpoints := ?_
            lower_pad := fun p hp j => (hLo p hp j).2.2.2
            upper_pad := fun p hp j => (hHi p hp j).2.2.2
            growth := fun p hp j => ⟨(hLo p hp j).2.2.1, (hHi p hp j).2.2.1⟩ }⟩
  · intro j x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxf | hxn <;> rcases Finset.mem_union.mp hy with hyf | hyn
    · exact hFixedGap j x hxf y hyf hxy
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hyn
      have habs := hKeep j q hq x hxf
      rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at habs
      exact habs.le
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxn
      have habs := hKeep j p hp y hyf
      rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)] at habs
      omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hyn
      have hpq : p ≠ q := fun he => (lt_irrefl _ (he ▸ hxy))
      have habs : (spacing : ℤ) < |cut j p - cut j q| := hApart j hp hq hpq
      rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)] at habs
      omega
  · intro p hp
    constructor
    · intro j
      exact ⟨(hLo p hp j).2.1, (hInner p hp j).2.1, (hHi p hp j).1⟩
    · intro j
      exact ⟨(hLo p hp j).1, (hLo p hp j).2.1.trans ((hInner p hp j).2.1.trans (hHi p hp j).1),
        (hHi p hp j).2.1⟩
  · intro p hp j
    constructor
    · change lo p j ∈ levels j
      by_cases he : (X p).lower j = B.lower j
      · exact (show lo p j = B.lower j from if_pos he).symm ▸ Finset.mem_union_left _ (hFaces j).1
      · exact (show lo p j = cut j (p, false) from if_neg he).symm ▸
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hLoKey p hp j he))
    · change hi p j ∈ levels j
      by_cases he : (X p).upper j = B.upper j
      · exact (show hi p j = B.upper j from if_pos he).symm ▸ Finset.mem_union_left _ (hFaces j).2
      · exact (show hi p j = cut j (p, true) from if_neg he).symm ▸
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hHiKey p hp j he))


namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)





end SpacedPeriodicEnclosureRoster

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_spacedPeriodicEnclosureRoster_p2mProof_2782b1725bf4 := @ContinuousRectangleTilings.exists_spacedPeriodicEnclosureRoster_p2mProof_2782b1725bf4
