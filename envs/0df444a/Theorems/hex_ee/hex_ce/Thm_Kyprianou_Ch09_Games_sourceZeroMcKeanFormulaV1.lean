-- Prove2me | Theorems.hex_ee.hex_ce.Thm_Kyprianou_Ch09_Games_sourceZeroMcKeanFormulaV1
-- name    : Kyprianou.Ch09.Games.sourceZeroMcKeanFormulaV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T02:58:00.842508+00:00
-- url     : https://prove2.me/theorems/eecebcd6-e885-5026-a9c5-0e6e52b448c7
-- title:
--   The zero-discount McKean value in scale coordinates
-- statement:
--   Express the killed-infimum hinge using the true weak survival CDF and a truncated exponential integral.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.MeasureTheory.Integral.Prod


open MeasureTheory Filter Set
open Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- The zero-discount McKean hinge is exactly the book's scale formula.
The formula uses the genuine weak survival CDF of the same infimum. -/

theorem Kyprianou.Ch09.Games.sourceZeroMcKeanFormulaV1 {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P) (hM : (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hW : IsScale ψ 0 W) (hK : 0 < K) :
    let p := d - ∫ w, S 1 w ∂P
    let e : E → WithTop ℝ≥0 := fun _ => ⊤
    killedInfimumMoment P ν X e = p / ψ 1 ∧
      mckeanPutFormula P ν X e K = fun x =>
        putGameCandidate K (ψ 1) (gameLowerBarrier K p (ψ 1)) x W := by sorry
