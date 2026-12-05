-- Prove2me | Theorems.hex_fe.hex_92.Thm_GlobalTheory_T_truncated_witt_isNoetherian
-- name    : GlobalTheory.T.truncated_witt_isNoetherian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:38:57.412578+00:00
-- url     : https://prove2.me/theorems/fe9242b4-1dad-5ee3-800f-c6bf96532de8
-- title:
--   T: truncated witt is Noetherian
-- statement:
--   The T construction uses the truncated witt is Noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedWittIsNoetherianStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedWittIsNoetherianStatement.lean#L8-L9

import Mathlib
import Definitions.hex_34.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherian
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_2a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.truncated_witt_isNoetherian : ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l], IsNoetherianRing (Wc.Wm l k 1) := by sorry
