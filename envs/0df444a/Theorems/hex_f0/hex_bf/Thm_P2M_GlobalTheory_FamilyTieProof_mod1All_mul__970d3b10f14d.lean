-- Prove2me | Theorems.hex_f0.hex_bf.Thm_P2M_GlobalTheory_FamilyTieProof_mod1All_mul__970d3b10f14d
-- name    : P2M_GlobalTheory_FamilyTieProof_mod1All_mul__970d3b10f14d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:05:42.490547+00:00
-- url     : https://prove2.me/theorems/f0bf9ad6-367f-57f9-baab-337faa6781a6
-- title:
--   P2 M Global Theory Family Tie Proof mod1 All mul  970d3b10f14d: P2 M Global Theory Family Tie Proof mod1 All mul  970d3b10f14d
-- statement:
--   The P2 M Global Theory Family Tie Proof mod1 All mul  970d3b10f14d construction uses the P2 M Global Theory Family Tie Proof mod1 All mul  970d3b10f14d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyEqTensorPowerVacuum.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyEqTensorPowerVacuum.lean#L22-L27

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_6c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanksStatement
import Definitions.hex_cb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOneStatement
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddingsStatement
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.FamilyTieProof

theorem P2M_GlobalTheory_FamilyTieProof_mod1All_mul__970d3b10f14d {a b : ℂ} (ha : StandardLatticesGL3.Mod1All a) (hb : StandardLatticesGL3.Mod1All b) : StandardLatticesGL3.Mod1All (a * b) := by sorry

alias «GlobalTheory».«FamilyTieProof».«mod1All_mul'» := P2M_GlobalTheory_FamilyTieProof_mod1All_mul__970d3b10f14d
