-- Prove2me | Theorems.hex_f6.hex_e8.Thm_CrystallineSemistableComparison_Om_Nt2F_hdg_iso_of_ing
-- name    : CrystallineSemistableComparison.Om.Nt2F.hdg_iso_of_ing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:02.450869+00:00
-- url     : https://prove2.me/theorems/f6e888c9-2dfc-5f3d-a46c-74e10649633e
-- title:
--   Nt2 F: hdg iso of ing
-- statement:
--   The Nt2 F construction uses the hdg iso of ing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/FormToCOBijectiveI.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/FormToCOBijectiveI.lean#L103-L125

import Mathlib
import Definitions.hex_fa.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_BridgeLApply
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechFormsAddSmulStatement
import Definitions.hex_fc.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijectiveStatement
import Definitions.hex_86.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmulStatement
import Definitions.hex_b3.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_FormCochPullPf
import Definitions.hex_25.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfPull
import Definitions.hex_c7.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_FormToCOBijectiveI
import Theorems.hex_97.hex_86.Thm_CrystallineSemistableComparison_Om_Cech_cechOmAdd_smul
import Theorems.hex_49.hex_15.Thm_CrystallineSemistableComparison_Om_Cech_cechOm_pull
import Theorems.hex_05.hex_ba.Thm_CrystallineSemistableComparison_Om_Cech_formCoch_pull
import Theorems.hex_2e.hex_b0.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_bijective
import Theorems.hex_52.hex_e8.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_smul
import Theorems.hex_36.hex_e0.Thm_CrystallineSemistableComparison_Om_Glob_glob_iso
import Theorems.hex_7d.hex_9a.Thm_CrystallineSemistableComparison_Om_hdg_iso
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_CompanionTheory_OmBridge_formToCO_smul
import Theorems.hex_83.hex_12.Thm_GlobalTheory_CompanionTheory_OmCech_cechOmAdd_smul
import Theorems.hex_61.hex_d2.Thm_GlobalTheory_CompanionTheory_OmCech_formToCO_bijective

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
open CategoryTheory AlgebraicGeometry GlobalTheory.CechDR GlobalTheory.HodgeCoh
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2F
open CrystallineSemistableComparison.Om.Glob CrystallineSemistableComparison.Om.Cech CrystallineSemistableComparison.Om.Nt2

theorem CrystallineSemistableComparison.Om.Nt2F.hdg_iso_of_ing (hG : type_of% (@CrystallineSemistableComparison.Om.Glob.glob_iso _)) (hB : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_bijective _))
    (hS : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_smul _)) (hA : type_of% (@CrystallineSemistableComparison.Om.Cech.cechOmAdd_smul _))
    (hP : type_of% (@CrystallineSemistableComparison.Om.Cech.cechOm_pull _)) (hC : type_of% (@CrystallineSemistableComparison.Om.Cech.formCoch_pull _))
    (hR : CovRefine) (hH : PullHId) (hCi : PullCId) : type_of% (@CrystallineSemistableComparison.Om.hdg_iso _) := by sorry
