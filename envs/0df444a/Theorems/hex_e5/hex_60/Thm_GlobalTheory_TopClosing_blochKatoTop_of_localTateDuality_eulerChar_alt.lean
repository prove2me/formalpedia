-- Prove2me | Theorems.hex_e5.hex_60.Thm_GlobalTheory_TopClosing_blochKatoTop_of_localTateDuality_eulerChar_alt
-- name    : GlobalTheory.TopClosing.blochKatoTop_of_localTateDuality_eulerChar_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:15:52.687022+00:00
-- url     : https://prove2.me/theorems/e560646a-2fa0-5a24-96dc-233752a0b7b7
-- title:
--   Top Closing: bloch Kato Top of local Tate Duality euler Char alt
-- statement:
--   The Top Closing construction uses the bloch Kato Top of local Tate Duality euler Char alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoTopOfLocalTateDualityEulerChar.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoTopOfLocalTateDualityEulerChar.lean#L25-L42

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_e1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedLatticeCohomologyTheoremTOP
import Definitions.hex_de.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeOfPowMem
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionRuleStmt
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_57.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHoldsStatement
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsiStatement
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionSaturationUnramified
import Definitions.hex_7d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwistsStatement
import Definitions.hex_24.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysLitAll
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoTopOfLocalTateDualityEulerChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TopClosing

theorem GlobalTheory.TopClosing.blochKatoTop_of_localTateDuality_eulerChar_alt : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), tableLineDegreeTwo.aux₃ D HW F := by sorry
