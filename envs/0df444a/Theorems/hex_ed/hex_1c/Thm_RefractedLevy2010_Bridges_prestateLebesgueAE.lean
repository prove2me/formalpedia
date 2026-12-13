-- Prove2me | Theorems.hex_ed.hex_1c.Thm_RefractedLevy2010_Bridges_prestateLebesgueAE
-- name    : RefractedLevy2010.Bridges.prestateLebesgueAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:46:16.710867+00:00
-- url     : https://prove2.me/theorems/ed1cbb41-493f-5d97-b407-67ba89967f96
-- title:
--   Pre-jump and current states agree for almost every clock time
-- statement:
--   Countably many discontinuities are null for positive-time Lebesgue measure. Continuity at a time identifies the exact chosen left value.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.prestateLebesgueAE {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l)) :
    ∀ᵐ t ∂positiveTimeLebesgue, leftValue U t ω = U t ω  := by sorry
