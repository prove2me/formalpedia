-- Prove2me | Theorems.hex_f3.hex_3c.Thm_GlobalTheory_SepRows_RowRapidPf_separating_family_rapid_decay
-- name    : GlobalTheory.SepRows.RowRapidPf.separating_family_rapid_decay
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:37:12.150816+00:00
-- url     : https://prove2.me/theorems/f33c444a-aeb2-5dfd-b016-4f534259ccf3
-- title:
--   Row Rapid Pf: separating family rapid decay
-- statement:
--   The Row Rapid Pf construction uses the separating family rapid decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/RapidDecayOfSeparatingFamily.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/RapidDecayOfSeparatingFamily.lean#L14-L27

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_24.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelTowerRapidDecay
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_aa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelTowerRapidDecayStatement
import Definitions.hex_94.hex_35.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RapidDecayOfSeparatingFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepRows GlobalTheory.SepRows.RowRapidPf

theorem GlobalTheory.SepRows.RowRapidPf.separating_family_rapid_decay : _root_.GlobalTheory.FunPr.ThetaLocalInputs → RowTower → RowRapid := by sorry
