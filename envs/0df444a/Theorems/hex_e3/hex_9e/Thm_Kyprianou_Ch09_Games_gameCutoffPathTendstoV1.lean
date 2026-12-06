-- Prove2me | Theorems.hex_e3.hex_9e.Thm_Kyprianou_Ch09_Games_gameCutoffPathTendstoV1
-- name    : Kyprianou.Ch09.Games.gameCutoffPathTendstoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:56.819996+00:00
-- url     : https://prove2.me/theorems/e39ee967-9c8e-5478-941f-ac5a6369ecf2
-- title:
--   Pathwise Dynkin cutoff convergence with the double-infinity case
-- statement:
--   Finite truncations converge to the genuine lower-tie payoff if the fallback payoff converges to the prescribed reward when both stops are infinite.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

set_option autoImplicit false

open Filter Topology
open scoped NNReal

open Kyprianou.Ch09.Games
/-- A pathwise cutoff is eventually constant unless both stops are infinite.
At double infinity the cutoff convergence must be supplied explicitly. -/

theorem Kyprianou.Ch09.Games.gameCutoffPathTendstoV1 (low high cut : ℝ≥0 → ℝ)
    (terminal : ℝ) (τ σ : WithTop ℝ≥0)
    (ht : τ = ⊤ → σ = ⊤ → Tendsto (fun n : ℕ => cut n) atTop (𝓝 terminal)) :
    Tendsto (cappedGamePayoff low high cut τ σ) atTop
      (𝓝 (pathGamePayoff low high terminal τ σ)) := by sorry
