-- Prove2me | Theorems.hex_e9.hex_51.Thm_GlobalTheory_T_realization_smul
-- name    : GlobalTheory.T.realization_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:55:00.236936+00:00
-- url     : https://prove2.me/theorems/e951bf3c-0d2c-589a-b2f4-1485e336976e
-- title:
--   T: realization smul
-- statement:
--   The T construction uses the realization smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationSmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationSmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_67.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationSmul
import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.realization_smul : ∀ {Λ A B K : Type} [CommRing Λ] [CommRing A] [CommRing B] [Field K] (C : Chain.{1} Λ A B K) {j : ℕ} (c : Λ) (x : ∀ n, C.S n j) (f : Module.Dual K (C.V j) →+ B), C.Rho x f → C.Rho (c • x) ((AddMonoidHom.mulLeft (C.ι (C.lam c))).comp f) := by sorry
