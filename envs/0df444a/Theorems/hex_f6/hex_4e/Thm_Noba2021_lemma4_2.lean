-- Prove2me | Theorems.hex_f6.hex_4e.Thm_Noba2021_lemma4_2
-- name    : Noba2021.lemma4_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:33:08.561502+00:00
-- url     : https://prove2.me/theorems/f64e1ca5-5e60-59f0-93e9-44ad1cd7ccab
-- title:
--   Lemma 4.2: right derivatives in barrier
-- statement:
--   At every positive barrier, the right derivatives of expected dividends and injections with respect to the barrier are respectively minus the discounted first upper payment transform divided by one minus the cycle discount product, and that same derivative multiplied by the discounted lower passage transform. The denominator is strictly positive.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 4.2, equations (4.1)–(4.2).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma4_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x a : ℝ) (ha : 0 < a) :
  let den := 1 - nu M q a * nuX M q 0 a;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a / den)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a * nu M q a / den)) := by
  sorry

end Noba2021
