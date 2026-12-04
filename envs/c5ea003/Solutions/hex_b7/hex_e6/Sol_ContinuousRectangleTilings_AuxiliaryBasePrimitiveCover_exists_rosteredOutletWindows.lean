-- Prove2me | solution 1 for ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredOutletWindows
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:33:49.729481+00:00
-- url     : https://prove2.me/submissions/3e2f8183-229c-40a0-8a07-488509d29c2e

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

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

/-! Assign literal cap outlet positions to wide primitive rooms before
choosing the residues of the outlet widths. Every pair has a common
projected transverse direction, even when their normals differ. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

private theorem commonTransverseAxis (i k : Fin 3) : ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by
  revert i k
  decide

private theorem intervalSeparated_of_abs_lower
    {x y u v gap short : ℤ} (hx : u - x ≤ short) (hy : v - y ≤ short)
    (hLower : gap + short < |x - y|) :
    u + gap ≤ y ∨ v + gap ≤ x := by
  by_cases h : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hLower
    exact Or.inl (by omega)
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at hLower
    exact Or.inr (by omega)

/-- The large spatial request is independent of the original aperture
and movie height. There is one chosen location for each old core key. -/
theorem AuxiliaryBasePrimitiveCover.exists_rosteredOutletWindows_p2mProof_913512f14a81
    {M minimum bound : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M minimum bound V)
    {ι : Type} (I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (foreignNormal : ι → Fin 3) (C late budget : ℕ)
    (hM : 0 < M) (hCount : I.card + bound ≤ budget)
    (hForeign : ∀ p ∈ I, ∀ j ≠ foreignNormal p,
      (foreign p).upper j - (foreign p).lower j ≤ ((C + M : ℕ) : ℤ))
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C late + 2 * C + M) +
        endpointAvoidanceWidth budget M (late + C + M) : ℕ) : ℤ) ≤
        (H.box p).upper j - (H.box p).lower j) :
    ∃ offset : Fin H.count → Fin 3 → ℤ,
      (∀ p j, j ≠ H.normal p →
        (C : ℤ) ≤ offset p j ∧ (M : ℤ) ∣ offset p j ∧
        offset p j + 2 * (C : ℤ) + (M : ℤ) ≤ (H.box p).upper j - (H.box p).lower j) ∧
      ∀ (Q : Fin H.count → HalfOpenLatticeBox 3),
      (∀ p j, j ≠ H.normal p → (Q p).lower j = (H.box p).lower j + offset p j ∧
        (Q p).upper j - (Q p).lower j ≤ ((C + M : ℕ) : ℤ)) →
      (∀ p j, j ≠ H.normal p →
        (H.box p).lower j + (late : ℤ) ≤ (Q p).lower j ∧
        (Q p).upper j + (late : ℤ) ≤ (H.box p).upper j) ∧
      Pairwise (fun p q => (Q p).SeparatedBy (Q q) (late : ℤ)) ∧
      (∀ p q, q ∈ I → (Q p).SeparatedBy (foreign q) (late : ℤ)) := by
  classical
  let core (j : Fin 3) := Finset.univ.filter fun p : Fin H.count => j ≠ H.normal p
  let other (j : Fin 3) := I.filter fun p => j ≠ foreignNormal p
  let fixed (j : Fin 3) := (other j).image fun p => (foreign p).lower j
  let inset := max C late
  let avoid := late + C + M
  let search := endpointAvoidanceWidth budget M avoid
  let first (j : Fin 3) (p : Fin H.count) := (H.box p).lower j + (inset : ℤ)
  have hRosterCount (j : Fin 3) : (fixed j).card + (core j).card ≤ budget := by
    apply le_trans _ hCount
    apply Nat.add_le_add
    · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    · exact (Finset.card_filter_le _ _).trans (by simpa using H.count_le)
  have hRoster (j : Fin 3) := exists_separatedPeriodicCutRoster (core j) (fixed j)
    (first j) (fun p => (H.box p).lower j) budget M avoid (hRosterCount j) hM
  choose cut hCut hFixed hPair using hRoster
  let offset (p : Fin H.count) (j : Fin 3) := cut j p - (H.box p).lower j
  have hInside (p : Fin H.count) (j : Fin 3) (hj : j ≠ H.normal p) :
      (inset : ℤ) ≤ offset p j ∧ offset p j < (inset : ℤ) + (search : ℤ) ∧
        (M : ℤ) ∣ offset p j := by
    have hp : p ∈ core j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    obtain ⟨hLo, hHi, hMod⟩ := hCut j p hp
    change (H.box p).lower j + (inset : ℤ) ≤ cut j p at hLo
    change cut j p < (H.box p).lower j + (inset : ℤ) + (search : ℤ) at hHi
    exact ⟨by dsimp only [offset]; omega, by dsimp only [offset]; omega,
      Int.modEq_iff_dvd.mp hMod.symm⟩
  have hLate : (late : ℤ) ≤ inset := Int.ofNat_le.mpr (le_max_right _ _)
  have hC : (C : ℤ) ≤ inset := Int.ofNat_le.mpr (le_max_left _ _)
  have hRoom (p : Fin H.count) (j : Fin 3) (hj : j ≠ H.normal p) :
      2 * (inset : ℤ) + 2 * (C : ℤ) + (M : ℤ) + (search : ℤ) ≤
        (H.box p).upper j - (H.box p).lower j := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hWide p j hj
  refine ⟨offset, ?_, ?_⟩
  · intro p j hj
    obtain ⟨hl, hu, hp⟩ := hInside p j hj
    have hW := hRoom p j hj
    exact ⟨hC.trans hl, hp, by omega⟩
  · intro Q hQ
    have atCut (p : Fin H.count) (j : Fin 3) (hj : j ≠ H.normal p) :
        (Q p).lower j = cut j p := by
      rw [(hQ p j hj).1]
      dsimp only [offset]
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro p j hj
      obtain ⟨hl, hu, _⟩ := hInside p j hj
      obtain ⟨hLo, hWidth⟩ := hQ p j hj
      have hW := hRoom p j hj
      push_cast at hWidth
      exact ⟨by omega, by omega⟩
    · intro p q hpq
      obtain ⟨j, hjp, hjq⟩ := commonTransverseAxis (H.normal p) (H.normal q)
      have hp : p ∈ core j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩
      have hq : q ∈ core j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq⟩
      have hSep : (avoid : ℤ) < |cut j p - cut j q| := hPair j hp hq hpq
      rw [← atCut p j hjp, ← atCut q j hjq] at hSep
      refine ⟨j, intervalSeparated_of_abs_lower (hQ p j hjp).2 (hQ q j hjq).2 ?_⟩
      simpa only [avoid, Nat.cast_add, add_assoc] using hSep
    · intro p q hq
      obtain ⟨j, hjp, hjq⟩ := commonTransverseAxis (H.normal p) (foreignNormal q)
      have hp : p ∈ core j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩
      have hq' : (foreign q).lower j ∈ fixed j :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hjq⟩)
      have hSep := hFixed j p hp _ hq'
      rw [← atCut p j hjp] at hSep
      refine ⟨j, intervalSeparated_of_abs_lower (hQ p j hjp).2 (hForeign q hq j hjq) ?_⟩
      simpa only [avoid, Nat.cast_add, add_assoc] using hSep

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredOutletWindows_p2mProof_913512f14a81 := @ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredOutletWindows_p2mProof_913512f14a81
