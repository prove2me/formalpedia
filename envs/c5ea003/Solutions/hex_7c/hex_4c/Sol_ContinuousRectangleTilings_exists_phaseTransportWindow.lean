-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_phaseTransportWindow
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:55:41.467523+00:00
-- url     : https://prove2.me/submissions/eac18672-bf57-4ccf-af18-b6a7a13c6246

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation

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

/-! Literal normal intervals for terminal processor phases. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Each residue phase has a central interval of whole period blocks.
An ambient face is retained when it already has the right phase. Every
other normal cap has width at least the prescribed padding. -/
theorem exists_phaseTransportWindow_p2mProof_672cd7908008 (M : ℕ+) (pad : ℕ) (phase a b : ℤ)
    (hSize : 2 * ((pad : ℤ) + (M : ℤ)) < b - a) :
    ∃ lo hi : ℤ, ∃ blocks : ℕ,
      a ≤ lo ∧ hi ≤ b ∧ 0 < blocks ∧ hi = lo + ((blocks * (M : ℕ) : ℕ) : ℤ) ∧
      lo ≡ phase [ZMOD (M : ℤ)] ∧ hi ≡ phase [ZMOD (M : ℤ)] ∧
      (if a ≡ phase [ZMOD (M : ℤ)] then lo = a else (pad : ℤ) ≤ lo - a) ∧
      (if b ≡ phase [ZMOD (M : ℤ)] then hi = b else (pad : ℤ) ≤ b - hi) ∧
      lo - a < (pad : ℤ) + (M : ℤ) ∧ b - hi < (pad : ℤ) + (M : ℤ) ∧
      ∀ start finish : ℤ,
        start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
        (start = a ∨ (pad : ℤ) + (M : ℤ) ≤ start - a) →
        (finish = b ∨ (pad : ℤ) + (M : ℤ) ≤ b - finish) →
        lo ≤ start ∧ finish ≤ hi := by
  obtain ⟨high, low, hHigh, hLow, hHigh₁, hHigh₂, hLow₁, hLow₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase b a pad
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  let lo := if a ≡ phase [ZMOD (M : ℤ)] then a else low
  let hi := if b ≡ phase [ZMOD (M : ℤ)] then b else high
  have hL : a ≤ lo ∧ lo - a < (pad : ℤ) + (M : ℤ) ∧ lo ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : a ≡ phase [ZMOD (M : ℤ)]
    · simp only [lo, if_pos h]
      exact ⟨le_rfl, by omega, h⟩
    · simp only [lo, if_neg h]
      exact ⟨by omega, by omega, hLow⟩
  have hU : hi ≤ b ∧ b - hi < (pad : ℤ) + (M : ℤ) ∧ hi ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : b ≡ phase [ZMOD (M : ℤ)]
    · simp only [hi, if_pos h]
      exact ⟨le_rfl, by omega, h⟩
    · simp only [hi, if_neg h]
      exact ⟨by omega, by omega, hHigh⟩
  have hPos : 0 < hi - lo := by
    have := hL.2.1
    have := hU.2.1
    omega
  have hDiv : (M : ℤ) ∣ hi - lo := Int.modEq_iff_dvd.mp (hL.2.2.trans hU.2.2.symm)
  let total := (hi - lo).toNat
  have hTotal : (total : ℤ) = hi - lo := Int.toNat_of_nonneg hPos.le
  have hDivN : (M : ℕ) ∣ total := Int.natCast_dvd_natCast.mp (hTotal.symm ▸ hDiv)
  obtain ⟨blocks, hBlocks⟩ := hDivN
  have hBpos : 0 < blocks := by
    by_contra! hzero
    have hBzero : blocks = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hBzero, mul_zero] at hBlocks
    rw [hBlocks] at hTotal
    omega
  have hB : hi = lo + ((blocks * (M : ℕ) : ℕ) : ℤ) := by
    rw [hBlocks, Nat.mul_comm] at hTotal
    omega
  refine ⟨lo, hi, blocks, hL.1, hU.1, hBpos, hB, hL.2.2, hU.2.2, ?_, ?_, hL.2.1, hU.2.1, ?_⟩
  · by_cases h : a ≡ phase [ZMOD (M : ℤ)]
    · simp [lo, h]
    · simp only [lo, if_neg h]
      omega
  · by_cases h : b ≡ phase [ZMOD (M : ℤ)]
    · simp [hi, h]
    · simp only [hi, if_neg h]
      omega
  · intro start finish hStart hFinish hSL hSR
    constructor
    · rcases hSL with h | h
      · subst start
        simp [lo, hStart]
      · have := hL.2.1
        omega
    · rcases hSR with h | h
      · subst finish
        simp [hi, hFinish]
      · have := hU.2.1
        omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_phaseTransportWindow_p2mProof_672cd7908008 := @ContinuousRectangleTilings.exists_phaseTransportWindow_p2mProof_672cd7908008
