-- Prove2me | Theorems.hex_fc.hex_b7.Thm_GlobalTheory_GaugeRightInv_hs_eq_re_trace
-- name    : GlobalTheory.GaugeRightInv.hs_eq_re_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:34:10.383637+00:00
-- url     : https://prove2.me/theorems/fcb7a9a3-aa06-47c9-9f9f-8580f68777b2
-- title:
--   Gauge Right Inv: hs eq re trace
-- statement:
--   The Gauge Right Inv construction uses the hs eq re trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRiemannianHaarOnSubgroupMapMulRightUnitary.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRiemannianHaarOnSubgroupMapMulRightUnitary.lean#L101-L105

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.GaugeRightInv
open Topology

theorem GlobalTheory.GaugeRightInv.hs_eq_re_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Formalism.REAL.hs X = (trace (X * Xᴴ)).re := by sorry
