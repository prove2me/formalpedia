-- Prove2me | Theorems.hex_ec.hex_c4.Thm_GlobalTheory_LiftAdmitted_all_admitted
-- name    : GlobalTheory.LiftAdmitted.all_admitted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:53:45.167201+00:00
-- url     : https://prove2.me/theorems/ecc4aa18-ebfa-5826-bf4f-08a26256ab65
-- title:
--   Lift Admitted: all admitted
-- statement:
--   The Lift Admitted construction uses the all admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftingTheoremWachModuleLemmaHypothesesAdmitted.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftingTheoremWachModuleLemmaHypothesesAdmitted.lean#L20-L37

import Mathlib
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_2c.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LocalInputFourteenOfLocal
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_f5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaOperatorSemisimpleOfConclusionsStatement
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1fStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsExactAdm
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
import Definitions.hex_8d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulCocycle
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremWachModuleLemmaHypothesesAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.LiftAdmitted

theorem GlobalTheory.LiftAdmitted.all_admitted : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    LiftingTheory.admitted D HW F Cm ∧ CrystallineLiftingBounds.admitted D HW F Cm := by sorry
