-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_strictWholePhaseFinger_normalEnclosure
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:41:37.321046+00:00
-- url     : https://prove2.me/submissions/14b3c8e3-bcc2-42b8-9c05-0f89654da4f0

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phasePadding_endpoints (M : ℕ) (hM : 0 < M)
    (phase lower upper : ℤ) (gap : ℕ) :
    ∃ a b : ℤ,
      a ≡ phase [ZMOD (M : ℤ)] ∧ b ≡ phase [ZMOD (M : ℤ)] ∧
      lower - (gap : ℤ) - (M : ℤ) < a ∧ a ≤ lower - (gap : ℤ) ∧
      upper + (gap : ℤ) ≤ b ∧ b < upper + (gap : ℤ) + (M : ℤ) := by
  let origin := lower - (gap : ℤ) - (M : ℤ) + 1
  let a := residueLaneStart M origin 0 phase 0
  let b := residueLaneStart M (upper + (gap : ℤ)) 0 phase 0
  have hL := residueLaneStart_spec M hM origin 0 phase 0
  have hR := residueLaneStart_spec M hM (upper + (gap : ℤ)) 0 phase 0
  change origin + (0 : ℤ) * 0 ≤ a ∧ a < origin + (0 : ℤ) * 0 + (M : ℤ) ∧
    a ≡ phase [ZMOD (M : ℤ)] at hL
  change upper + (gap : ℤ) + (0 : ℤ) * 0 ≤ b ∧
    b < upper + (gap : ℤ) + (0 : ℤ) * 0 + (M : ℤ) ∧ b ≡ phase [ZMOD (M : ℤ)] at hR
  dsimp only [origin] at hL
  refine ⟨a, b, hL.2.2, hR.2.2, ?_, ?_, ?_, ?_⟩
  · have := hL.1; omega
  · have := hL.2.1; omega
  · have := hR.1; omega
  · have := hR.2.1; omega











end ContinuousRectangleTilings

end

/-! Actual noncontact native rooms avoid both cap boundary slices strictly. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_strictWholePhaseFinger_normalEnclosure_p2mProof_518109be4357 {d : ℕ} (A B : HalfOpenLatticeBox d)
    (axis : Fin d) (M : ℕ+) (pad room capDepth : ℕ) (lo hi phase : ℤ)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis)
    (hLoPhase : lo ≡ phase [ZMOD (M : ℤ)]) (hHiPhase : hi ≡ phase [ZMOD (M : ℤ)])
    (hCapLo : lo - A.lower axis ≤ (capDepth : ℤ))
    (hCapHi : A.upper axis - hi ≤ (capDepth : ℤ))
    (hSpan : 2 * ((room + pad + (M : ℕ) : ℕ) : ℤ) ≤ hi - lo)
    (hPad : room ≤ pad) (hInside : B.IsNestedIn A)
    (hFreeLo : B.lower axis = A.lower axis ∨
      ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ≤ B.lower axis - A.lower axis)
    (hFreeHi : B.upper axis = A.upper axis ∨
      ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis - B.upper axis) :
    ∃ a b : ℤ,
      let E := B.axisSlab axis a b
      B.IsNestedIn E ∧ E.IsNestedIn A ∧
      (a = A.lower axis ↔ B.lower axis = A.lower axis) ∧
      (b = A.upper axis ↔ B.upper axis = A.upper axis) ∧
      ((B.lower axis = a ∧ a = A.lower axis) ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      ((B.upper axis = b ∧ b = A.upper axis) ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      B.lower axis - a < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ∧
      b - B.upper axis < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ∧
      max lo a ≡ phase [ZMOD (M : ℤ)] ∧ min hi b ≡ phase [ZMOD (M : ℤ)] ∧
      (room : ℤ) ≤ min hi b - max lo a ∧
      (a < lo ↔ B.lower axis = A.lower axis ∧ A.lower axis < lo) ∧
      (hi < b ↔ B.upper axis = A.upper axis ∧ hi < A.upper axis) ∧
      (B.lower axis ≠ A.lower axis → lo < a) ∧ (B.upper axis ≠ A.upper axis → b < hi) := by
  let L := min (B.lower axis) (hi - (room : ℤ))
  let U := max (B.upper axis) (lo + (room : ℤ))
  obtain ⟨l, r, hl, hr, hl₁, hl₂, hr₁, hr₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase L U pad
  let a := if B.lower axis = A.lower axis then A.lower axis else l
  let b := if B.upper axis = A.upper axis then A.upper axis else r
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hroom : (room : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have hPad0 : (0 : ℤ) ≤ pad := Int.natCast_nonneg _
  have hRoom0 : (0 : ℤ) ≤ room := Int.natCast_nonneg _
  have hCap0 : (0 : ℤ) ≤ capDepth := Int.natCast_nonneg _
  have hOrder := hInside axis
  have hSpan' : 2 * ((room : ℤ) + pad + M) ≤ hi - lo := by
    simpa only [Nat.cast_add] using hSpan
  have hFreeLo' := hFreeLo
  have hFreeHi' := hFreeHi
  simp only [Nat.cast_add] at hFreeLo' hFreeHi'
  have hL : L ≤ B.lower axis ∧ L ≤ hi - (room : ℤ) := ⟨min_le_left _ _, min_le_right _ _⟩
  have hU : B.upper axis ≤ U ∧ lo + (room : ℤ) ≤ U := ⟨le_max_left _ _, le_max_right _ _⟩
  have hLower : A.lower axis ≤ a ∧ a ≤ B.lower axis ∧
      ((B.lower axis = a ∧ a = A.lower axis) ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      (a + (room : ℤ) ≤ hi) ∧
      (B.lower axis ≠ A.lower axis → lo < a ∧ a ≡ phase [ZMOD (M : ℤ)]) := by
    by_cases h : B.lower axis = A.lower axis
    · simp only [a, if_pos h]
      exact ⟨le_rfl, h.ge, Or.inl ⟨h, True.intro⟩, by omega, fun hn => (hn h).elim⟩
    · have hf := hFreeLo'.resolve_left h
      have hMin : lo + (pad : ℤ) + M ≤ L := le_min (by omega) (by omega)
      have ha : lo < l := by omega
      simp only [a, if_neg h]
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, fun _ => ⟨ha, hl⟩⟩
  have hUpper : B.upper axis ≤ b ∧ b ≤ A.upper axis ∧
      ((B.upper axis = b ∧ b = A.upper axis) ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      (lo + (room : ℤ) ≤ b) ∧
      (B.upper axis ≠ A.upper axis → b < hi ∧ b ≡ phase [ZMOD (M : ℤ)]) := by
    by_cases h : B.upper axis = A.upper axis
    · simp only [b, if_pos h]
      exact ⟨h.le, le_rfl, Or.inl ⟨h, True.intro⟩, by omega, fun hn => (hn h).elim⟩
    · have hf := hFreeHi'.resolve_left h
      have hMax : U ≤ hi - (pad : ℤ) - M := max_le (by omega) (by omega)
      have hb : r < hi := by omega
      simp only [b, if_neg h]
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, fun _ => ⟨hb, hr⟩⟩
  have hLloss : B.lower axis - L ≤ (capDepth : ℤ) + room := by
    by_cases h : B.lower axis ≤ hi - (room : ℤ)
    · simp only [L, min_eq_left h]
      omega
    · rw [show L = hi - (room : ℤ) from min_eq_right (by omega)]
      omega
  have hUloss : U - B.upper axis ≤ (capDepth : ℤ) + room := by
    by_cases h : lo + (room : ℤ) ≤ B.upper axis
    · simp only [U, max_eq_left h]
      omega
    · rw [show U = lo + (room : ℤ) from max_eq_right (by omega)]
      omega
  have hLossLower : B.lower axis - a < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) := by
    by_cases h : B.lower axis = A.lower axis
    · simp only [a, if_pos h, h, sub_self, Nat.cast_add]
      omega
    · simp only [a, if_neg h, Nat.cast_add]
      omega
  have hLossUpper : b - B.upper axis < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) := by
    by_cases h : B.upper axis = A.upper axis
    · simp only [b, if_pos h, h, sub_self, Nat.cast_add]
      omega
    · simp only [b, if_neg h, Nat.cast_add]
      omega
  have hRoom : (room : ℤ) ≤ b - a := by
    by_cases h : B.lower axis = A.lower axis
    · by_cases h' : B.upper axis = A.upper axis
      · simp only [a, b, if_pos h, if_pos h']
        omega
      · simp only [a, b, if_pos h, if_neg h']
        omega
    · simp only [a, if_neg h]
      have hb := hUpper.1
      omega
  have hInner : (room : ℤ) ≤ min hi b - max lo a := by
    have hA := hLower.2.2.2.1
    have hB := hUpper.2.2.2.1
    rcases le_total lo a with h | h
    · rw [max_eq_right h]
      have hh : a + (room : ℤ) ≤ min hi b := le_min hA (by omega)
      omega
    · rw [max_eq_left h]
      have hh : lo + (room : ℤ) ≤ min hi b := le_min (by omega) hB
      omega
  have hPhaseLower : max lo a ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : B.lower axis = A.lower axis
    · simpa only [a, if_pos h, max_eq_left hLo] using hLoPhase
    · have hp := (hLower.2.2.2.2 h).2
      rcases le_total lo a with hc | hc
      · simpa only [max_eq_right hc] using hp
      · simpa only [max_eq_left hc] using hLoPhase
  have hPhaseUpper : min hi b ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : B.upper axis = A.upper axis
    · simpa only [b, if_pos h, min_eq_left hHi] using hHiPhase
    · have hp := (hUpper.2.2.2.2 h).2
      rcases le_total hi b with hc | hc
      · simpa only [min_eq_left hc] using hHiPhase
      · simpa only [min_eq_right hc] using hp
  refine ⟨a, b, ?_, ?_, ?_, ?_, hLower.2.2.1, hUpper.2.2.1,
    hLossLower, hLossUpper, hPhaseLower, hPhaseUpper, hInner, ?_, ?_,
    (fun h => (hLower.2.2.2.2 h).1), (fun h => (hUpper.2.2.2.2 h).1)⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLower.2.1 (And.intro hOrder.2.1 hUpper.1)
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      exact ⟨le_rfl, (hInside j).2.1, le_rfl⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLower.1 (And.intro (by omega : a ≤ b) hUpper.2.1)
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hInside j
  · by_cases h : B.lower axis = A.lower axis
    · simp [a, h]
    · have hh := (hLower.2.2.2.2 h).1
      simp only [h, iff_false]
      exact fun he => by omega
  · by_cases h : B.upper axis = A.upper axis
    · simp [b, h]
    · have hh := (hUpper.2.2.2.2 h).1
      simp only [h, iff_false]
      exact fun he => by omega
  · by_cases h : B.lower axis = A.lower axis
    · simp [a, h]
    · have hh := (hLower.2.2.2.2 h).1
      simp only [h, false_and, iff_false]
      exact hh.not_gt
  · by_cases h : B.upper axis = A.upper axis
    · simp [b, h]
    · have hh := (hUpper.2.2.2.2 h).1
      simp only [h, false_and, iff_false]
      exact hh.not_gt



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_strictWholePhaseFinger_normalEnclosure_p2mProof_518109be4357 := @ContinuousRectangleTilings.exists_strictWholePhaseFinger_normalEnclosure_p2mProof_518109be4357
