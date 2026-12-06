-- Prove2me | Theorems.hex_f4.hex_da.Thm_Kyprianou_Ch09_Games_gameCutoffComparisonV1
-- name    : Kyprianou.Ch09.Games.gameCutoffComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:43:08.094318+00:00
-- url     : https://prove2.me/theorems/f4da20ad-5a1d-5d39-aa81-853042774bad
-- title:
--   Pathwise Dynkin cutoff bounds from the contact conditions
-- statement:
--   Contact at a finite stop and the payoff bounds compare the candidate with finite cutoff gains, preserving lower ties.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff

open Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- At a finite cutoff, the customer contact equality gives the lower
inequality and the cancellation contact equality gives the upper
inequality. In the undecided branch evaluate both at the cutoff itself. -/

theorem Kyprianou.Ch09.Games.gameCutoffComparisonV1 (L H V : ℝ≥0 → ℝ) (τ σ : WithTop ℝ≥0) (n : ℕ) :
    let t := gameCap τ σ n
    (∀ U : ℝ≥0 → ℝ, cappedGamePayoff L H U τ σ n =
      if τ ≤ σ ∧ τ ≤ ↑(n : ℝ≥0) then L t
      else if σ < τ ∧ σ ≤ ↑(n : ℝ≥0) then H t
      else U t) ∧
    ((∀ t, L t ≤ V t) → (∀ s : ℝ≥0, σ = ↑s → V s = H s) →
      cappedGamePayoff L H L τ σ n ≤ V t) ∧
    ((∀ t, V t ≤ H t) → (∀ s : ℝ≥0, τ = ↑s → V s = L s) →
      V t ≤ cappedGamePayoff L H V τ σ n) := by sorry
