-- Prove2me | Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
-- name    : CapacityGap_Tilt
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:08.172362+00:00
-- url     : https://prove2.me/theorems/de0f35fe-8a20-595b-b631-d81b57c74c51
-- title:
--   Change of mask law and evaluation of the mean masked Weyl purity
-- statement:
--   Change of mask law and evaluation of the mean masked Weyl purity.
--   All statements are finite sums and apply at any total coordinate count.
--
--   With independent retention, a fixed Weyl label survives with probability \(w^{|\mathrm{supp}|}\). The identity itself is a polynomial identity. The probability of a mask under independent retention.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Tilt.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
namespace Nonadditivity.Tilt

open Finset



/-- With independent retention, a fixed Weyl label survives with probability
\(w^{|\mathrm{supp}|}\). The identity itself is a polynomial identity. -/
theorem supportSurvival {m : ℕ} (w : ℝ) (S : Finset (Fin m)) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (if ∀ j ∈ S, b j = true then (1 : ℝ) else 0)) = w ^ S.card := by
  classical
  let g (i : Fin m) (bit : Bool) : ℝ :=
    (if bit then w else 1-w) * (if i ∈ S then (if bit then 1 else 0) else 1)
  have form (b : Fin m → Bool) :
      (∏ i, g i (b i)) = (∏ i, if b i then w else 1-w) *
        (if ∀ j ∈ S, b j = true then (1 : ℝ) else 0) := by
    unfold g
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ j ∈ S, b j = true
    · rw [if_pos h]
      exact Finset.prod_eq_one (by intro i _; by_cases hi : i ∈ S <;> simp [hi, h])
    · rw [if_neg h]
      push Not at h
      obtain ⟨j, hj, hb⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hb])
  simp_rw [← form]
  rw [← Fintype.prod_sum]
  have row (i : Fin m) : (∑ bit, g i bit) = if i ∈ S then w else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [row]
  simp




/-- The probability of a mask under independent retention. -/
noncomputable def maskMass {m : ℕ} (q : ℝ) (b : Fin m → Bool) : ℝ :=
  ∏ i, if b i then q else 1-q











end Nonadditivity.Tilt


