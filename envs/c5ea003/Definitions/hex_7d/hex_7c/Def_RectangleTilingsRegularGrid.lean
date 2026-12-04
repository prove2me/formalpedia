-- Prove2me | Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
-- name    : RectangleTilingsRegularGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:24:51.79349+00:00
-- url     : https://prove2.me/theorems/7d7caf63-3855-5e4a-a040-d8361ccfd227
-- title:
--   RectangleTilingsRegularGrid

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-!
# Regular interval subdivisions for planar backgrounds

Cut an interval into steps of length C, with the final positive step
absorbing the remainder. Each step has length between C and 2C.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The last cut is the actual interval endpoint. -/
def regularIntervalCut (start : ℤ) (N C k : ℕ) : ℤ :=
  if k < N / C then start + ((k * C : ℕ) : ℤ) else start + (N : ℤ)

theorem regularIntervalCut_end (start : ℤ) (N C : ℕ) :
    regularIntervalCut start N C (N / C) = start + (N : ℤ) := by
  simp [regularIntervalCut]

theorem regularIntervalCut_start (start : ℤ) (N C : ℕ)
    (hC : 0 < C) (hN : C ≤ N) : regularIntervalCut start N C 0 = start := by
  have hpos : 0 < N / C := Nat.div_pos hN hC
  simp [regularIntervalCut, hpos]

theorem regularIntervalCut_width (start : ℤ) (N C k : ℕ) (hC : 0 < C) (hk : k < N / C) :
    (C : ℤ) ≤ regularIntervalCut start N C (k + 1) - regularIntervalCut start N C k ∧
    regularIntervalCut start N C (k + 1) - regularIntervalCut start N C k ≤ 2 * (C : ℤ) := by
  by_cases hnext : k + 1 < N / C
  · rw [regularIntervalCut, regularIntervalCut, if_pos hnext, if_pos hk]
    have he : ((k + 1) * C : ℕ) = k * C + C := by ring
    rw [he, Nat.cast_add]
    constructor <;> omega
  · have he : N / C = k + 1 := by omega
    have hsum : N = k * C + C + N % C := by
      have h := Nat.mod_add_div N C
      rw [he] at h
      calc
        N = N % C + C * (k + 1) := h.symm
        _ = k * C + C + N % C := by ring
    have hmod' : ((N % C : ℕ) : ℤ) < (C : ℤ) := by exact_mod_cast Nat.mod_lt N hC
    have hsum' : ((N : ℕ) : ℤ) = ((k * C : ℕ) : ℤ) + (C : ℤ) + ((N % C : ℕ) : ℤ) := by
      exact_mod_cast hsum
    rw [regularIntervalCut, regularIntervalCut, if_neg hnext, if_pos hk, hsum']
    constructor <;> omega

theorem regularIntervalCut_strictMonoOn (start : ℤ) (N C : ℕ) (hC : 0 < C) :
    StrictMonoOn (regularIntervalCut start N C) (Set.Iic (N / C)) := by
  intro k _ l hl hkl
  have hl' : l ≤ N / C := hl
  have hk : k < N / C := hkl.trans_le hl'
  rw [regularIntervalCut, if_pos hk, regularIntervalCut]
  split_ifs with h
  · have hmul : ((k * C : ℕ) : ℤ) < ((l * C : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hkl hC
    omega
  · have hmul : k * C < (N / C) * C := Nat.mul_lt_mul_of_pos_right hk hC
    have hdvd : (N / C) * C ≤ N := Nat.div_mul_le_self N C
    have hn : ((k * C : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hmul.trans_le hdvd
    omega

/-- Every point of the full interval lies in one unique regular cell. -/
theorem existsUnique_regularIntervalCell (start : ℤ) (N C : ℕ) (hC : 0 < C) (hN : C ≤ N)
    (x : ℤ) (hx : start ≤ x ∧ x < start + (N : ℤ)) :
    ∃! k : Fin (N / C),
      regularIntervalCut start N C k.val ≤ x ∧ x < regularIntervalCut start N C (k.val + 1) := by
  classical
  let q := N / C
  let cut := regularIntervalCut start N C
  have hq : 0 < q := Nat.div_pos hN hC
  let eligible := (Finset.range q).filter (fun k => cut k ≤ x)
  have hnonempty : eligible.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩⟩
    simpa [cut, regularIntervalCut_start start N C hC hN] using hx.1
  let k := eligible.max' hnonempty
  obtain ⟨hk, hkl⟩ := Finset.mem_filter.mp (Finset.max'_mem eligible hnonempty)
  have hkq := Finset.mem_range.mp hk
  have hkr : x < cut (k + 1) := by
    by_contra! h
    by_cases hv : k + 1 < q
    · have hmem : k + 1 ∈ eligible := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, h⟩
      have hh := eligible.le_max' (k + 1) hmem
      change k + 1 ≤ k at hh
      omega
    · have he : k + 1 = q := by omega
      rw [he] at h
      have hlast : start + (N : ℤ) ≤ x := by
        simpa only [cut, q, regularIntervalCut_end] using h
      exact (not_lt_of_ge hlast) hx.2
  refine ⟨⟨k, hkq⟩, ⟨hkl, hkr⟩, fun l hl => ?_⟩
  apply Fin.ext
  have hs := regularIntervalCut_strictMonoOn start N C hC
  obtain hlk | he | hkl' := lt_trichotomy l.val k
  · have hle : cut (l.val + 1) ≤ cut k :=
      hs.monotoneOn (show l.val + 1 ≤ q by omega) hkq.le (by omega)
    exact (not_lt_of_ge (hle.trans hkl) hl.2).elim
  · exact he
  · have hle : cut (k + 1) ≤ cut l.val :=
      hs.monotoneOn (show k + 1 ≤ q by omega) l.isLt.le (by omega)
    exact (not_lt_of_ge (hle.trans hl.1) hkr).elim

/-- Fit a single endpoint to a regular cut, leaving a positive margin
between C and 3C. Boundary-contact endpoints stay exactly at the boundary. -/
theorem exists_regularLowerCut (start : ℤ) (N C : ℕ) (hC : 0 < C) (hN : C ≤ N)
    (u : ℤ) (hU : u ≤ start + (N : ℤ))
    (hgap : u = start ∨ (C : ℤ) ≤ u - start) :
    ∃ k ≤ N / C,
      (u = start ∧ regularIntervalCut start N C k = u) ∨
      ((C : ℤ) ≤ u - regularIntervalCut start N C k ∧
        u - regularIntervalCut start N C k ≤ 3 * (C : ℤ)) := by
  rcases hgap with he | hg
  · refine ⟨0, Nat.zero_le _, Or.inl ⟨he, ?_⟩⟩
    rw [regularIntervalCut_start start N C hC hN, he]
  · obtain ⟨k, hk, _⟩ := existsUnique_regularIntervalCell start N C hC hN (u - (C : ℤ))
      ⟨by omega, by omega⟩
    have hw := (regularIntervalCut_width start N C k.val hC k.isLt).2
    exact ⟨k.val, k.isLt.le, Or.inr ⟨by omega, by omega⟩⟩

theorem exists_regularUpperCut (start : ℤ) (N C : ℕ) (hC : 0 < C) (hN : C ≤ N)
    (u : ℤ) (hU : start ≤ u)
    (hgap : u = start + (N : ℤ) ∨ (C : ℤ) ≤ start + (N : ℤ) - u) :
    ∃ k ≤ N / C,
      (u = start + (N : ℤ) ∧ regularIntervalCut start N C k = u) ∨
      ((C : ℤ) ≤ regularIntervalCut start N C k - u ∧
        regularIntervalCut start N C k - u ≤ 3 * (C : ℤ)) := by
  rcases hgap with he | hg
  · refine ⟨N / C, le_rfl, Or.inl ⟨he, ?_⟩⟩
    rw [regularIntervalCut_end, he]
  · obtain ⟨k, hk, _⟩ := existsUnique_regularIntervalCell start N C hC hN (u + (C : ℤ) - 1)
      ⟨by omega, by omega⟩
    have hw := (regularIntervalCut_width start N C k.val hC k.isLt).2
    exact ⟨k.val + 1, k.isLt, Or.inr ⟨by omega, by omega⟩⟩

end ContinuousRectangleTilings


