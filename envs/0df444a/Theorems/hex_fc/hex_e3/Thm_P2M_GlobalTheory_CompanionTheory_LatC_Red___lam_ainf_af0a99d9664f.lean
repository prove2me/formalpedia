-- Prove2me | Theorems.hex_fc.hex_e3.Thm_P2M_GlobalTheory_CompanionTheory_LatC_Red___lam_ainf_af0a99d9664f
-- name    : P2M_GlobalTheory_CompanionTheory_LatC_Red___lam_ainf_af0a99d9664f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:11.870622+00:00
-- url     : https://prove2.me/theorems/fce37da3-6752-5fbc-8042-84acb86b4588
-- title:
--   P2 M Global Theory Companion Theory Lat C Red   lam ainf af0a99d9664f: P2 M Global Theory Companion Theory Lat C Red   lam ainf af0a99d9664f
-- statement:
--   The P2 M Global Theory Companion Theory Lat C Red   lam ainf af0a99d9664f construction uses the P2 M Global Theory Companion Theory Lat C Red   lam ainf af0a99d9664f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelXiMemIdealAndThetaCompat.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelXiMemIdealAndThetaCompat.lean#L16-L20

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
import Definitions.hex_aa.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelXiMemIdealAndThetaCompat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC GlobalTheory.CompanionTheory.LatC.Red
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_LatC_Red___lam_ainf_af0a99d9664f (h : LevHyp l K M) (k : ℕ) (w : Ainf l) :
    (lev h k).ι ((lev h k).lam (algebraMap (Ainf l) (Acris l) w)) = fk l k w := by sorry

alias «GlobalTheory».«CompanionTheory».«LatC».«Red».«ι_lam_ainf» := P2M_GlobalTheory_CompanionTheory_LatC_Red___lam_ainf_af0a99d9664f
