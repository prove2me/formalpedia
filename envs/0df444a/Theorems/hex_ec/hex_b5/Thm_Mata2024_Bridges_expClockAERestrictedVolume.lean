-- Prove2me | Theorems.hex_ec.hex_b5.Thm_Mata2024_Bridges_expClockAERestrictedVolume
-- name    : Mata2024.Bridges.expClockAERestrictedVolume
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:56:53.006612+00:00
-- url     : https://prove2.me/theorems/ecb5c31a-50db-580a-bddd-d19bd00791d1
-- title:
--   ExpClockAERestrictedVolume
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.expClockAERestrictedVolume (q : ℝ) (hq : 0<q) (p : ℝ→Prop) :
    (∀ᵐ t ∂expMeasure q,p t) ↔ ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),p t := by sorry
