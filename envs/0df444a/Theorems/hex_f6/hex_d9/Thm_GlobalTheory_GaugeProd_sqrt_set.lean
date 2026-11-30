-- Prove2me | Theorems.hex_f6.hex_d9.Thm_GlobalTheory_GaugeProd_sqrt_set
-- name    : GlobalTheory.GaugeProd.sqrt_set
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:37:38.8341+00:00
-- url     : https://prove2.me/theorems/f6d9385e-6a26-4cf4-9e19-485a652ec24c
-- title:
--   Gauge Prod: sqrt set
-- statement:
--   The Gauge Prod construction uses the sqrt set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoOfSqueeze.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoOfSqueeze.lean#L79-L81

import Mathlib
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.GaugeProd
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

theorem GlobalTheory.GaugeProd.sqrt_set {A : Type*} (f : A → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    {x | Real.sqrt (f x) ≤ r} = {x | f x ≤ r ^ 2} := by sorry
