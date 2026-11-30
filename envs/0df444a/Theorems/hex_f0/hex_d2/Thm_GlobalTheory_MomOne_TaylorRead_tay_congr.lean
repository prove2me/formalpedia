-- Prove2me | Theorems.hex_f0.hex_d2.Thm_GlobalTheory_MomOne_TaylorRead_tay_congr
-- name    : GlobalTheory.MomOne.TaylorRead.tay_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:37:59.010494+00:00
-- url     : https://prove2.me/theorems/f0d29c3c-4546-4c9a-ab78-4c8a8802d6eb
-- title:
--   Taylor Read: tay congr
-- statement:
--   The Taylor Read construction uses the tay congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesInChartRingHomLaws.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesInChartRingHomLaws.lean#L37-L40

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TaylorRead

theorem GlobalTheory.MomOne.TaylorRead.tay_congr {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) : tay F = tay G := by sorry
