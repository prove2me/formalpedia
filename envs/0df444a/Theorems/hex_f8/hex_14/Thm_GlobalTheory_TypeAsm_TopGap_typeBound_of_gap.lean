-- Prove2me | Theorems.hex_f8.hex_14.Thm_GlobalTheory_TypeAsm_TopGap_typeBound_of_gap
-- name    : GlobalTheory.TypeAsm.TopGap.typeBound_of_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:42:05.661404+00:00
-- url     : https://prove2.me/theorems/f814d02a-fc25-5718-9547-98a034ad8bd9
-- title:
--   Top Gap: type Bound of gap
-- statement:
--   The Top Gap construction uses the type Bound of gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TypePOfLargeGapDiscreteSeriesBessel.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TypePOfLargeGapDiscreteSeriesBessel.lean#L15-L24

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_ba.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocDatCOfBesselOfW
import Definitions.hex_f0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataTailBoundClosedFormLargeGapsStatement
import Definitions.hex_79.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeBoundAtTermsOfLocalDataStatement
import Definitions.hex_a0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairCountBoundOfSiegelMassRatiosStatement
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeFactorNonneg
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMassRatioUnimodularDefinite
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeMassRatio
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TypePOfLargeGapDiscreteSeriesBessel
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
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.TopGap

theorem GlobalTheory.TypeAsm.TopGap.typeBound_of_gap :
    GlobalTheory.GapIn.Hyp → Formalism.L2.SG.LocWSOf.BesselOfW → Formalism.L2.SG.RowsPos.TypeP := by sorry
