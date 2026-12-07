-- Prove2me | Theorems.hex_f5.hex_a2.Thm_GlobalTheory_JumpStatement_holds_all_alt
-- name    : GlobalTheory.JumpStatement.holds_all_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:52:24.0924+00:00
-- url     : https://prove2.me/theorems/f5a235f1-c56a-5154-864c-fd1e3e519c16
-- title:
--   Jump Statement: holds all alt
-- statement:
--   The Jump Statement construction uses the holds all alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/HoldsAll.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/HoldsAll.lean#L11-L11

import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamFamilyAway
import Definitions.hex_05.hex_58.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_StmtJHolds
import Definitions.hex_7f.hex_f0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HoldsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.JumpStatement

theorem GlobalTheory.JumpStatement.holds_all_alt : ∀ D : D7, _root_.Formalism.MainNotions.AdmissibleParameterJ.JumpClosed D := by sorry
