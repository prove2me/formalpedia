-- Prove2me | Theorems.hex_df.hex_d1.Thm_P2M_GlobalTheory_HalfAverage_heisO_add__18c766be1822
-- name    : P2M_GlobalTheory_HalfAverage_heisO_add__18c766be1822
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:21:46.701942+00:00
-- url     : https://prove2.me/theorems/dfd1ba9d-37e1-5a64-9e19-c8fa4cd0c5b4
-- title:
--   P2 M Global Theory Half Average heis O add  18c766be1822: P2 M Global Theory Half Average heis O add  18c766be1822
-- statement:
--   The P2 M Global Theory Half Average heis O add  18c766be1822 construction uses the P2 M Global Theory Half Average heis O add  18c766be1822 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictionWeilDataTwistCharacterTrivialSplitPla.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictionWeilDataTwistCharacterTrivialSplitPla.lean#L52-L53

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_bd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLeftInverseIsotropicFrameKillingEmbeddingStatement
import Definitions.hex_a1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplementStatement
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionComplementTranslatesLocallyConstStatement
import Definitions.hex_87.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfInvariantFormIsotropicAverageNeZeroStatement
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPosIntegralHalfAdelicMatrixLeftMulEqStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_28.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWeilDataTwistCharacterTrivialSplitPla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfAverage
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
variable {D : D7}

theorem P2M_GlobalTheory_HalfAverage_heisO_add__18c766be1822 (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (w : WO S T) (f g : WO S T → ℂ) :
    heisO ψ S T w (f + g) = heisO ψ S T w f + heisO ψ S T w g := by sorry

alias «GlobalTheory».«HalfAverage».«heisO_add'» := P2M_GlobalTheory_HalfAverage_heisO_add__18c766be1822
