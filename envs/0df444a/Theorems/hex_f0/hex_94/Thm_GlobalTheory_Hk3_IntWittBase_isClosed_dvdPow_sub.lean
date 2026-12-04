-- Prove2me | Theorems.hex_f0.hex_94.Thm_GlobalTheory_Hk3_IntWittBase_isClosed_dvdPow_sub
-- name    : GlobalTheory.Hk3.IntWittBase.isClosed_dvdPow_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:29:48.736288+00:00
-- url     : https://prove2.me/theorems/f094587f-8189-5091-80b4-2d24b4ac0bcc
-- title:
--   Int Witt Base: is Closed dvd Pow sub
-- statement:
--   The Int Witt Base construction uses the is Closed dvd Pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLimitDvdUniformizerPowCauchy.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLimitDvdUniformizerPowCauchy.lean#L25-L37

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_11.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLimitDvdUniformizerPowCauchy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWittBase
open Formalism.UG GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWittBase.isClosed_dvdPow_sub {ϖ : L} (h0 : ϖ ≠ 0) (m : ℕ) (c : L) : IsClosed {x : L | DvdPow ϖ m (x - c)} := by sorry
