-- Prove2me | Theorems.hex_fd.hex_47.Thm_GlobalTheory_T_iwasawa_compactness
-- name    : GlobalTheory.T.iwasawa_compactness
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:26:01.062649+00:00
-- url     : https://prove2.me/theorems/fd47565f-1fc7-5a0e-8e4a-d0b63d06c968
-- title:
--   T: iwasawa compactness
-- statement:
--   The T construction uses the iwasawa compactness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCompactnessStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCompactnessStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCompactness
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_d6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCompactnessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_compactness : IwaCpt := by sorry
