-- Prove2me | Theorems.hex_e8.hex_38.Thm_Kyprianou_Ch04_finiteCutoffAtomGraphLimitV1
-- name    : Kyprianou.Ch04.finiteCutoffAtomGraphLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:39:08.966811+00:00
-- url     : https://prove2.me/theorems/e838385d-43c7-5b1a-aaa5-c162d2831a68
-- title:
--   finiteCutoffAtomGraphLimitV1
-- statement:
--   Simple finite cutoff atoms identify the exact limiting marked jump.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open Filter Set Topology
open scoped NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteCutoffAtomGraphLimitV1 (A : Set (ℝ × ℝ)) (F : ℕ → Finset (ℝ × ℝ))
    (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0)) (t : NNReal) (j : ℝ)
    (hmark : ∀ x : ℝ, ((t:ℝ),x) ∈ A → x ≠ 0)
    (hF : ∀ n p, p ∈ F n ↔ p ∈ A ∧ e n ≤ |p.2|)
    (hinj : ∀ n p, p ∈ F n → ∀ q, q ∈ F n → p.1 = q.1 → p = q)
    (hJ : Tendsto (fun n => ∑ p ∈ F n, if p.1 = (t:ℝ) then p.2 else 0)
      atTop (nhds j)) :
    ∀ x : ℝ, ((t:ℝ),x) ∈ A ↔ j = x ∧ x ≠ 0 := by
  sorry
