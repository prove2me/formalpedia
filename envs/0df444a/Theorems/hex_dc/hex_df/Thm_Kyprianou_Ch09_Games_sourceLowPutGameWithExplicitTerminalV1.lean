-- Prove2me | Theorems.hex_dc.hex_df.Thm_Kyprianou_Ch09_Games_sourceLowPutGameWithExplicitTerminalV1
-- name    : Kyprianou.Ch09.Games.sourceLowPutGameWithExplicitTerminalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:24:19.363757+00:00
-- url     : https://prove2.me/theorems/dcdf3c8e-3cbb-537e-8bdc-163f744020de
-- title:
--   Low-penalty perpetual put game with terminal penalty
-- statement:
--   At the unique interior barrier the holder and writer use the lower exercise and upper strike passage times. The both-infinite payoff is δ; finite payoff and ties remain unchanged.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.14; Baurdoux and Kyprianou (2008), §10.

import Definitions.hex_1f.hex_bf.Def_Kyprianou_Ch09_GameRegimesExplicitTerminal
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.MeasureTheory.Measure.Dirac

open Filter MeasureTheory Set
open Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Low-penalty saddle for the explicit terminal-penalty game. It uses the
same underlying law for the shifted-strike ordinary put and the game. -/

theorem Kyprianou.Ch09.Games.sourceLowPutGameWithExplicitTerminalV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K δ z : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P) (hM : (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hK : 0 < K) (hδ : 0 ≤ δ) (hW : IsScale ψ 0 W)
    (hZlo : gameLowerBarrier K (d - ∫ w, S 1 w ∂P) (ψ 1) < z)
    (hZhi : z < Real.log K) (hP : gamePenaltyAt K (ψ 1) z W = δ) :
    ∀ x : ℝ,
      penalisedPutGameWithTerminal P F X K δ x δ =
        putLowPenaltyValue K (ψ 1) z δ x W ∧
      PutGameSaddleWithTerminal P F X K δ x δ
        (firstStrictBelow (fun t w => x + X t w) z)
        (firstStrictAbove (fun t w => x + X t w) (Real.log K)) := by sorry
