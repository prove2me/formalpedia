-- Prove2me | Theorems.hex_db.hex_e3.Thm_P2M_GlobalTheory_TermScales_finE_toFin__e509052663d7
-- name    : P2M_GlobalTheory_TermScales_finE_toFin__e509052663d7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:02:53.777477+00:00
-- url     : https://prove2.me/theorems/dbe33e46-e8fa-5312-be78-208180966a1d
-- title:
--   P2 M Global Theory Term Scales fin E to Fin  e509052663d7: P2 M Global Theory Term Scales fin E to Fin  e509052663d7
-- statement:
--   The P2 M Global Theory Term Scales fin E to Fin  e509052663d7 construction uses the P2 M Global Theory Term Scales fin E to Fin  e509052663d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowTestTupleTermMeasuresDifferByScalars.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowTestTupleTermMeasuresDifferByScalars.lean#L23-L28

import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_43.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestLastColumnLevelIffGridVertexLevelVolumeOnStatement
import Definitions.hex_7c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestTopLevelLastIffGridVertexLevelVolumeOneStatement
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_ad.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestTupleTermMeasuresDifferByScalars
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped NNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.TermScales
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem P2M_GlobalTheory_TermScales_finE_toFin__e509052663d7 (V : HSp D) (g : GA D V) : Lev.finE V (GlobalTheory.AutMult.toFin V g : GA D V) = Lev.finE V g := by sorry

alias «GlobalTheory».«TermScales».«finE_toFin'» := P2M_GlobalTheory_TermScales_finE_toFin__e509052663d7
