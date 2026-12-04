-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_extendingDiagonalCapShoulder
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:10:01.06151+00:00
-- url     : https://prove2.me/submissions/e520c600-c5c3-4170-99a5-d8101133fe2a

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_b6.hex_5c.Thm_ContinuousRectangleTilings_exists_capRoomStretch

/-! Stretch each cap array's two shoulders and keep the array itself literal. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem exists_extendingDiagonalCapShoulder_p2mProof_44f154f18a15 (M : ℕ+) (n : ℕ) (box : Fin n → HalfOpenLatticeBox 3)
    (low high : Site 3) (hRoom : ∀ j, low j < high j)
    (f : Fin 3 → ℤ → ℤ) (hf : ∀ j, StrictMono (f j)) (hM : ∀ j u, f j u ≡ u [ZMOD (M : ℤ)])
    (W0 W : ℤ) (hW0 : 0 < W0) (hW : W0 ≤ W) (hPer : (M : ℤ) ∣ W - W0)
    (hIn : ∀ p j, low j < (box p).lower j - W0 ∧ (box p).upper j + W0 < high j)
    (hPos : ∀ p j, (box p).lower j < (box p).upper j)
    (hPair : ∀ p q : Fin n, p.val < q.val → ∀ j, (box p).upper j + W0 ≤ (box q).lower j - W0)
    (hExtra : ∀ j, (2 * (n : ℤ)) * (W - W0) ≤ f j (high j) - f j (low j) - (high j - low j)) :
    ∃ g : Fin 3 → ℤ → ℤ, (∀ j, StrictMono (g j)) ∧ (∀ j u, g j u ≡ u [ZMOD (M : ℤ)]) ∧
    (∀ j u, u ≤ low j ∨ high j ≤ u → g j u = f j u) ∧
    (∀ p j, g j ((box p).upper j) - g j ((box p).lower j) = (box p).upper j - (box p).lower j ∧
      g j ((box p).lower j - W0) = g j ((box p).lower j) - W ∧
      g j ((box p).upper j + W0) = g j ((box p).upper j) + W) := by
  classical
  let cut (j : Fin 3) (p : Fin n × Bool) :=
    if p.2 then (box p.1).upper j else (box p.1).lower j - 1
  let jump (_ : Fin n × Bool) := W - W0
  have hCut (j : Fin 3) (p : Fin n × Bool) : low j ≤ cut j p ∧ cut j p < high j := by
    obtain ⟨p, b⟩ := p
    have hi := hIn p j
    have hp := hPos p j
    cases b <;> simp only [cut, Bool.false_eq_true, if_false, if_true] <;> omega
  have hTotal (j : Fin 3) : ∑ p : Fin n × Bool, jump p ≤ f j (high j) - f j (low j) - (high j - low j) := by
    simpa only [jump, Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Finset.card_univ, Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : ℤ) 2] using hExtra j
  have construct (j : Fin 3) := exists_capRoomStretch (Finset.univ : Finset (Fin n × Bool)) (cut j) jump
    M (f j) (hf j) (hM j) (low j) (high j) (hRoom j) (fun p _ =>
      ⟨(hCut j p).1, (hCut j p).2, sub_nonneg.mpr hW, hPer⟩) (hTotal j)
  choose g hg hPhase hEdge hWidths using construct
  refine ⟨g, hg, hPhase, hEdge, ?_⟩
  intro p j
  let a := (box p).lower j
  let b := (box p).upper j
  have hLast (q : Fin n) (hq : q.val < p.val) (s : Bool) : cut j (q, s) < a - W0 := by
    have h := hPair q p hq j
    have hp := hPos q j
    change _ ≤ a - W0 at h
    cases s <;> simp only [cut, Bool.false_eq_true, if_false, if_true] <;> omega
  have hNext (q : Fin n) (hq : p.val < q.val) (s : Bool) : b + W0 ≤ cut j (q, s) := by
    have h := hPair p q hq j
    have hp := hPos q j
    change b + W0 ≤ _ at h
    cases s <;> simp only [cut, Bool.false_eq_true, if_false, if_true] <;> omega
  have hOther (q : Fin n × Bool) (hq : q.1 ≠ p) (x y : ℤ) (hx : a - W0 ≤ x) (hy : y ≤ b + W0) :
      ¬ (x ≤ cut j q ∧ cut j q < y) := by
    obtain ⟨q, s⟩ := q
    change q ≠ p at hq
    rcases lt_or_gt_of_ne (fun t => hq (Fin.ext t)) with h | h
    · have hh := hLast q h s
      omega
    · have hh := hNext q h s
      omega
  have hEqCut : cut j (p, false) = a - 1 ∧ cut j (p, true) = b := ⟨rfl, rfl⟩
  have hLw : low j < a - W0 := (hIn p j).1
  have hUw : b + W0 < high j := (hIn p j).2
  have hab : a < b := hPos p j
  have hInner : (∑ q : Fin n × Bool, if a ≤ cut j q ∧ cut j q < b then jump q else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    apply if_neg
    by_cases h : q.1 = p
    · obtain ⟨q, s⟩ := q
      change q = p at h
      subst q
      cases s
      · rw [hEqCut.1]
        omega
      · rw [hEqCut.2]
        omega
    · exact hOther q h a b (by omega) (by omega)
  have hLower : (∑ q : Fin n × Bool, if a - W0 ≤ cut j q ∧ cut j q < a then jump q else 0) = W - W0 := by
    rw [Finset.sum_eq_single (p, false)]
    · rw [if_pos (by rw [hEqCut.1]; omega)]
    · intro q _ hq
      apply if_neg
      by_cases h : q.1 = p
      · obtain ⟨q, s⟩ := q
        change q = p at h
        subst q
        cases s
        · exact (hq rfl).elim
        · rw [hEqCut.2]
          omega
      · exact hOther q h (a - W0) a le_rfl (by omega)
    · simp
  have hUpper : (∑ q : Fin n × Bool, if b ≤ cut j q ∧ cut j q < b + W0 then jump q else 0) = W - W0 := by
    rw [Finset.sum_eq_single (p, true)]
    · rw [if_pos (by rw [hEqCut.2]; omega)]
    · intro q _ hq
      apply if_neg
      by_cases h : q.1 = p
      · obtain ⟨q, s⟩ := q
        change q = p at h
        subst q
        cases s
        · rw [hEqCut.1]
          omega
        · exact (hq rfl).elim
      · exact hOther q h b (b + W0) (by omega) le_rfl
    · simp
  have hi := hWidths j a b (by omega) hab.le (by omega)
  have hl := hWidths j (a - W0) a hLw.le (by omega) (by omega)
  have hu := hWidths j b (b + W0) (by omega) (by omega) hUw
  rw [hInner] at hi
  rw [hLower] at hl
  rw [hUpper] at hu
  change g j b - g j a = b - a ∧ g j (a - W0) = g j a - W ∧ g j (b + W0) = g j b + W
  exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_extendingDiagonalCapShoulder_p2mProof_44f154f18a15 := @ContinuousRectangleTilings.exists_extendingDiagonalCapShoulder_p2mProof_44f154f18a15
