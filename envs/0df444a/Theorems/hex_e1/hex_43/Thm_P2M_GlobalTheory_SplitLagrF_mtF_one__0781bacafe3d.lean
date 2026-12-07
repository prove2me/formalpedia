-- Prove2me | Theorems.hex_e1.hex_43.Thm_P2M_GlobalTheory_SplitLagrF_mtF_one__0781bacafe3d
-- name    : P2M_GlobalTheory_SplitLagrF_mtF_one__0781bacafe3d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:05.082665+00:00
-- url     : https://prove2.me/theorems/e1436c50-b549-5fc3-9c60-1e55499d7b7c
-- title:
--   P2 M Global Theory Split Lagr F mt F one  0781bacafe3d: P2 M Global Theory Split Lagr F mt F one  0781bacafe3d
-- statement:
--   The P2 M Global Theory Split Lagr F mt F one  0781bacafe3d construction uses the P2 M Global Theory Split Lagr F mt F one  0781bacafe3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SplitPlaceSiegelLawDiagonalLagrangianCharacter.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SplitPlaceSiegelLawDiagonalLagrangianCharacter.lean#L23-L25

import Mathlib
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_2f.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_WeilDatumDoubledTargetSiegelRuleImports
import Definitions.hex_a8.hex_85.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacterIm
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_ce.hex_83.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsForm
import Definitions.hex_a2.hex_7a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF

theorem P2M_GlobalTheory_SplitLagrF_mtF_one__0781bacafe3d {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : mtF σ J 1 = 1 := by sorry

alias «GlobalTheory».«SplitLagrF».«mtF_one'» := P2M_GlobalTheory_SplitLagrF_mtF_one__0781bacafe3d
