-- Prove2me | Theorems.hex_ec.hex_3a.Thm_GlobalTheory_CoordDivision_seg_of_eq_zero
-- name    : GlobalTheory.CoordDivision.seg_of_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:25.985712+00:00
-- url     : https://prove2.me/theorems/ec3a178c-7b74-44cc-b961-29bc96e2ab88
-- title:
--   Coord Division: seg of eq zero
-- statement:
--   The Coord Division construction uses the seg of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L38-L39

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
open GlobalTheory GlobalTheory.CoordDivision

theorem GlobalTheory.CoordDivision.seg_of_eq_zero {e : ℕ} (k : Fin e) (t : ℝ) {z : Fin e → ℂ} (hz : z k = 0) : seg k t z = z := by sorry
