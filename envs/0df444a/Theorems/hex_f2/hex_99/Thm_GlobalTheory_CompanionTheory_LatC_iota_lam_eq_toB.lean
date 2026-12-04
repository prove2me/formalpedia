-- Prove2me | Theorems.hex_f2.hex_99.Thm_GlobalTheory_CompanionTheory_LatC_iota_lam_eq_toB
-- name    : GlobalTheory.CompanionTheory.LatC.iota_lam_eq_toB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:05.07038+00:00
-- url     : https://prove2.me/theorems/f299bf71-858c-55b8-8975-19a3fb5be841
-- title:
--   Lat C: iota lam eq to B
-- statement:
--   The Lat C construction uses the iota lam eq to B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelIotaLamEqToB.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelIotaLamEqToB.lean#L19-L28

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC

theorem GlobalTheory.CompanionTheory.LatC.iota_lam_eq_toB {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ) :
    ∀ (c : (per l K).A) (y : (per l K).P), (y : (per l K).B) = (per l K).i c →
      (lev h k).ι ((lev h k).lam c) = (lev h k).toB y := by sorry
