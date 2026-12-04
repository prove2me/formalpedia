-- Prove2me | Theorems.hex_fd.hex_ce.Thm_GlobalTheory_T_level_iota_lam_eq_toB
-- name    : GlobalTheory.T.level_iota_lam_eq_toB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:38:01.714159+00:00
-- url     : https://prove2.me/theorems/fdce349b-3c1a-5e15-88e3-32265c9521fa
-- title:
--   T: level iota lam eq to B
-- statement:
--   The T construction uses the level iota lam eq to B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelIotaLamEqToBStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelIotaLamEqToBStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToB
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_12.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_iota_lam_eq_toB : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ (c : (per l K).A) (y : (per l K).P), (y : (per l K).B) = (per l K).i c → (lev h k).ι ((lev h k).lam c) = (lev h k).toB y := by sorry
