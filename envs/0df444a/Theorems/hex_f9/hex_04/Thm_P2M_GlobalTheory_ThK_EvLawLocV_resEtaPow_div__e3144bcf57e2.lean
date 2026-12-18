-- Prove2me | Theorems.hex_f9.hex_04.Thm_P2M_GlobalTheory_ThK_EvLawLocV_resEtaPow_div__e3144bcf57e2
-- name    : P2M_GlobalTheory_ThK_EvLawLocV_resEtaPow_div__e3144bcf57e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:57:42.649227+00:00
-- url     : https://prove2.me/theorems/f904289e-634f-50c4-8127-465771bcd83f
-- title:
--   P2 M Global Theory Th K Ev Law Loc V res Eta Pow div  e3144bcf57e2: P2 M Global Theory Th K Ev Law Loc V res Eta Pow div  e3144bcf57e2
-- statement:
--   The P2 M Global Theory Th K Ev Law Loc V res Eta Pow div  e3144bcf57e2 construction uses the P2 M Global Theory Th K Ev Law Loc V res Eta Pow div  e3144bcf57e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeALocalPartTriple.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeALocalPartTriple.lean#L26-L34

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModelsStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvLawLocV

theorem P2M_GlobalTheory_ThK_EvLawLocV_resEtaPow_div__e3144bcf57e2 {R E : Type} [CommRing R] [CommRing E] [Algebra R E] [Invertible (2 : R)] {K : Subgroup Rˣ}
    {χ₁ χ₂ : Eˣ →* Circle} {m n : ℕ} (h₁ : ResEtaPow K χ₁ m) (h₂ : ResEtaPow K χ₂ n) :
    ResEtaPow K (χ₁ / χ₂) (m + n) := by sorry

alias «GlobalTheory».«ThK».«EvLawLocV».«resEtaPow_div'» := P2M_GlobalTheory_ThK_EvLawLocV_resEtaPow_div__e3144bcf57e2
