-- Prove2me | Theorems.hex_f0.hex_00.Thm_GlobalTheory_Amp_Cheb_isClosed_GG
-- name    : GlobalTheory.Amp.Cheb.isClosed_GG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:20:51.100364+00:00
-- url     : https://prove2.me/theorems/f0009db3-f412-4d1f-805a-11c8c5768932
-- title:
--   Cheb: is Closed GG
-- statement:
--   The Cheb construction uses the is Closed GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TailMassLeOfMajorantLengthMomentBound.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TailMassLeOfMajorantLengthMomentBound.lean#L12-L14

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Definitions.hex_ab.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TailMassLeOfMajorantLengthMomentBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Cheb

theorem GlobalTheory.Amp.Cheb.isClosed_GG (k r : ℕ) : IsClosed (GG k r) := by sorry
