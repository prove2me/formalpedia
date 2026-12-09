-- Prove2me | Theorems.hex_e3.hex_93.Thm_CrystallineSemistableComparison_Pb_LsG_ls_seq
-- name    : CrystallineSemistableComparison.Pb.LsG.ls_seq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:21:08.968902+00:00
-- url     : https://prove2.me/theorems/e393a4df-33be-5510-8306-3c1611d32b81
-- title:
--   Ls G: ls seq
-- statement:
--   The Ls G construction uses the ls seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/LsSeqEq.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/LsSeqEq.lean#L31-L55

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_0a.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatWittTowerLevelStatement
import Definitions.hex_cf.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelRestrictionBijectiveStatement
import Definitions.hex_e8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlatStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Definitions.hex_ab.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTowerStatement
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfLevelIsosStatement
import Definitions.hex_c2.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_LsSeqEq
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open CrystallineSemistableComparison.Ls

theorem CrystallineSemistableComparison.Pb.LsG.ls_seq {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K)
    (hM : M.Sm) (j : ℕ) :
    Nonempty (CrystallineSemistableComparison.Tw.LSeq l (Wc.HS l (B.schFn M.p) r.ρ j) (Wc.HS l (B.schFn M.p) r.ρ (j + 1))) := by sorry
