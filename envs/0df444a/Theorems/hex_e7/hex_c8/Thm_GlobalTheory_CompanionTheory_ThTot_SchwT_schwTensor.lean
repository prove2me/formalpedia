-- Prove2me | Theorems.hex_e7.hex_c8.Thm_GlobalTheory_CompanionTheory_ThTot_SchwT_schwTensor
-- name    : GlobalTheory.CompanionTheory.ThTot.SchwT.schwTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:21:38.471674+00:00
-- url     : https://prove2.me/theorems/e7c89010-12fd-5586-ac4d-90de72a06c07
-- title:
--   Schw T: schw Tensor
-- statement:
--   The Schw T construction uses the schw Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L186-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L186-L220

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.ThTot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.SchwT

theorem GlobalTheory.CompanionTheory.ThTot.SchwT.schwTensor : SchwTensor := by sorry
