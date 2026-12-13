-- Prove2me | Theorems.hex_dd.hex_09.Thm_RefractedLevy2010_Bridges_creepingAsExitMinusJumps
-- name    : RefractedLevy2010.Bridges.creepingAsExitMinusJumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:53:04.347122+00:00
-- url     : https://prove2.me/theorems/dd09d026-3814-5835-b3b1-76efa1a18644
-- title:
--   Continuous ruin is total exit minus strict jump ruin
-- statement:
--   Split the finite exit landing into zero and strictly negative cases; the latter is the actual compensated lower-killed jump integral.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.creepingAsExitMinusJumps {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hx : 0 ≤ x)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q) (d : ℝ → ℝ) (hd : HasDensity P U q (lower U 0) d) :
    exitValue P q (lower U 0) {ω | U (lower U 0 ω).toNNReal ω = 0} =
      exitValue P q (lower U 0) univ -
        (∫⁻ y, ENNReal.ofReal (d y)*X.ν (Iio 0 ∩ {z | y+z < 0})).toReal  := by sorry
