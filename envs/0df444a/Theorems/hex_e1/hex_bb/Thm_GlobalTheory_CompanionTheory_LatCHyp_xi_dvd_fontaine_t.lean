-- Prove2me | Theorems.hex_e1.hex_bb.Thm_GlobalTheory_CompanionTheory_LatCHyp_xi_dvd_fontaine_t
-- name    : GlobalTheory.CompanionTheory.LatCHyp.xi_dvd_fontaine_t
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:24.573178+00:00
-- url     : https://prove2.me/theorems/e1bbd4c6-aaff-571d-9de0-91b32d393138
-- title:
--   Lat CHyp: xi dvd fontaine t
-- statement:
--   The Lat CHyp construction uses the xi dvd fontaine t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfEquiv.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfEquiv.lean#L98-L99

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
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
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatCHyp.xi_dvd_fontaine_t : xiB l ∣ tBdR l := by sorry
