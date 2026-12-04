-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_singleHoleContraction
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:43:47.435717+00:00
-- url     : https://prove2.me/submissions/d0804640-5cdf-4564-a8fd-f6b089bde76f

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
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Compress the interior of one physical hole while preserving exterior gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings



/-- Only cells inside the original hole's coordinate interval are
    compressed. Opposite clearance, true contacts and all endpoint
    residues are preserved exactly. -/
theorem exists_singleHoleContraction_p2mProof_cecc1e69fcb4 {d : ℕ} (ambient physical : HalfOpenLatticeBox d)
    (M : ℕ+) (minimum : ℕ) (hMin : 0 < minimum)
    (hNested : physical.IsNestedIn ambient)
    (hWide : ∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) :
    Nonempty (SingleHoleContraction (M : ℕ) minimum ambient physical) := by
  let w (j : Fin d) := physical.upper j - physical.lower j
  let small (j : Fin d) := (minimum : ℤ) + (w j - (minimum : ℤ)) % (M : ℤ)
  let upper (j : Fin d) := physical.lower j + small j
  let extra (j : Fin d) := physical.upper j - upper j
  let base : HalfOpenLatticeBox d := ⟨ambient.lower, fun j => ambient.upper j - extra j⟩
  let hole : HalfOpenLatticeBox d := ⟨physical.lower, upper⟩
  let f (j : Fin d) (t : ℤ) := t + if upper j ≤ t then extra j else 0
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hW (j : Fin d) : (minimum : ℤ) ≤ small j ∧ small j < (minimum : ℤ) + (M : ℤ) ∧ small j ≤ w j := by
    have h := hWide j
    have h₀ := Int.emod_nonneg (w j - (minimum : ℤ)) hM.ne'
    have h₁ := Int.emod_lt_of_pos (w j - (minimum : ℤ)) hM
    have hq := Int.ediv_nonneg (show 0 ≤ w j - (minimum : ℤ) from sub_nonneg.mpr h) hM.le
    have h₂ := Int.emod_add_mul_ediv (w j - (minimum : ℤ)) (M : ℤ)
    have h₃ := mul_nonneg hM.le hq
    dsimp only [small]
    omega
  have hExtra (j : Fin d) : 0 ≤ extra j := by
    have h := (hW j).2.2
    dsimp only [extra, upper, w] at *
    omega
  have hDvd (j : Fin d) : (M : ℤ) ∣ extra j := by
    refine ⟨(w j - (minimum : ℤ)) / (M : ℤ), ?_⟩
    have h := Int.emod_add_mul_ediv (w j - (minimum : ℤ)) (M : ℤ)
    dsimp only [extra, upper, small, w] at h ⊢
    omega
  have hPL (j : Fin d) : physical.lower j < upper j := by
    have hh := (hW j).1
    have hg : (0 : ℤ) < minimum := by exact_mod_cast hMin
    dsimp only [upper]
    omega
  have hBU (j : Fin d) : upper j ≤ ambient.upper j - extra j := by
    have h := (hNested j).2.2
    dsimp only [extra]
    omega
  have hPhase (j : Fin d) (t : ℤ) : Int.ModEq (M : ℤ) (f j t) t := by
    by_cases h : upper j ≤ t
    · simpa only [f, if_pos h, add_zero] using
        (Int.ModEq.refl t).add (Int.modEq_zero_iff_dvd.mpr (hDvd j))
    · simp only [f, if_neg h, add_zero, Int.ModEq.refl]
  have hMono (j : Fin d) : StrictMono (f j) := by
    intro t u htu
    have hh := hExtra j
    change t + (if upper j ≤ t then extra j else 0) < u + (if upper j ≤ u then extra j else 0)
    split_ifs <;> omega
  have hLower (j : Fin d) (t : ℤ) (ht : t ≤ physical.lower j) : f j t = t := by
    have h : ¬ upper j ≤ t := fun hh => not_le_of_gt (hPL j) (hh.trans ht)
    simp only [f, if_neg h, add_zero]
  have hUpper (j : Fin d) (t : ℤ) (ht : upper j ≤ t) : f j t = t + physical.upper j - upper j := by
    simp only [f, if_pos ht, extra]
    omega
  refine ⟨⟨base, hole, f, hMono, ?_, hPhase, ?_, ?_, ?_, ?_, ?_, ?_, hLower, hUpper⟩⟩
  · intro j t
    have h := (hPhase j (t + 1)).sub (hPhase j t)
    change Int.ModEq (M : ℤ) (f j (t + 1) - f j t) 1
    simpa only [add_sub_cancel_left] using h
  · apply HalfOpenLatticeBox.ext <;> funext j
    · exact hLower j (ambient.lower j) (hNested j).1
    · change f j (ambient.upper j - extra j) = ambient.upper j
      rw [hUpper _ _ (hBU j)]
      dsimp only [extra]
      omega
  · apply HalfOpenLatticeBox.ext <;> funext j
    · exact hLower j _ le_rfl
    · change f j (upper j) = physical.upper j
      rw [hUpper _ _ le_rfl]
      omega
  · exact fun j => ⟨(hNested j).1, (hPL j).le, hBU j⟩
  · intro j
    have h := hW j
    change (minimum : ℤ) ≤ physical.lower j + small j - physical.lower j ∧
      physical.lower j + small j - physical.lower j < ((minimum + (M : ℕ) : ℕ) : ℤ)
    push_cast
    omega
  · intro j
    rfl
  · intro j
    change ambient.upper j - extra j - upper j = ambient.upper j - physical.upper j
    dsimp only [extra]
    omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_singleHoleContraction_p2mProof_cecc1e69fcb4 := @ContinuousRectangleTilings.exists_singleHoleContraction_p2mProof_cecc1e69fcb4
