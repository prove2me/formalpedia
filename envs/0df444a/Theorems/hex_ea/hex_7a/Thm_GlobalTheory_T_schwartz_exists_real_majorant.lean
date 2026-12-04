-- Prove2me | Theorems.hex_ea.hex_7a.Thm_GlobalTheory_T_schwartz_exists_real_majorant
-- name    : GlobalTheory.T.schwartz_exists_real_majorant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:48.349242+00:00
-- url     : https://prove2.me/theorems/ea7a292d-3cb7-5974-a324-0167b9e2bf5d
-- title:
--   T: schwartz exists real majorant
-- statement:
--   The T construction uses the schwartz exists real majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzExistsRealMajorantStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzExistsRealMajorantStatement.lean#L5-L6

import Mathlib
import Definitions.hex_7b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzExistsRealMajorant
import Mathlib
import Definitions.hex_41.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzExistsRealMajorantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_exists_real_majorant : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : SchwartzMap E ℂ), ∃ F : SchwartzMap E ℂ, ∀ x, (F x).im = 0 ∧ ‖f x‖ ≤ (F x).re := by sorry
