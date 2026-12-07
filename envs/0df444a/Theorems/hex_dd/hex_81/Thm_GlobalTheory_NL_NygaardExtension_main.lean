-- Prove2me | Theorems.hex_dd.hex_81.Thm_GlobalTheory_NL_NygaardExtension_main
-- name    : GlobalTheory.NL.NygaardExtension.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:43:02.940833+00:00
-- url     : https://prove2.me/theorems/dd81eb83-597c-5226-886a-cf8e0f2f8f7e
-- title:
--   Nygaard Extension: main
-- statement:
--   The Nygaard Extension construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleComparisonOfWachBasis.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleComparisonOfWachBasis.lean#L107-L114

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.NygaardExtension
set_option maxHeartbeats 1600000

theorem GlobalTheory.NL.NygaardExtension.main : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    p1eL D.loc D.locA HW F := by sorry
