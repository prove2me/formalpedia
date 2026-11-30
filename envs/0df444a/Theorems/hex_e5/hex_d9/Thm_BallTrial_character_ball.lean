-- Prove2me | Theorems.hex_e5.hex_d9.Thm_BallTrial_character_ball
-- name    : BallTrial.character_ball
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:20:29.335003+00:00
-- url     : https://prove2.me/theorems/e5d90161-e2d7-4f67-947a-3d8e7db83966
-- title:
--   Nonvanishing of a nonprincipal Dirichlet L-function from a ball margin
-- statement:
--   Let $J=[3/4,1]+i[9{,}999{,}999+1/4,10{,}000{,}000]$ and let $\chi$ be a nonprincipal Dirichlet character. Suppose $c,s\in J$, the center $c$ has rational coordinates, and $|s-c|<r$. Let $M\geq0$ bound $|L'(z,\chi)|$ on $J$ and let $A\in\mathbb C$ satisfy $|L(c,\chi)-A|\leq e$. Then
--
--   $$
--   Mr+e<|A|\quad\Longrightarrow\quad L(s,\chi)\ne 0.
--   $$
--
--   This is a pointwise test for the unit-height certificate when the derivative and center enclosures are available.
-- source:
--   Paired local trial for the Prove2Me unit-height certificate, https://prove2.me/theorems/458479ec-80ed-41ca-9e08-9f4753b887b0.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

open Set Complex

theorem BallTrial.character_ball {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    {p : ℚ × ℚ} {s A : ℂ} {M r e : ℝ} :
    let J : Set ℂ := reProdIm (Icc (3 / 4) 1) (Icc (9999999 + 1 / 4) 10000000)
    let c : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
    c ∈ J → s ∈ J → 0 ≤ M → dist s c < r →
      (∀ z ∈ J, ‖deriv χ.LFunction z‖ ≤ M) →
      ‖χ.LFunction c - A‖ ≤ e → M * r + e < ‖A‖ → χ.LFunction s ≠ 0 := by sorry
