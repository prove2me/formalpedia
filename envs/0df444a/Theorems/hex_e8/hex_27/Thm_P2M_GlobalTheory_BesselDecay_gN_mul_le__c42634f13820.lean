-- Prove2me | Theorems.hex_e8.hex_27.Thm_P2M_GlobalTheory_BesselDecay_gN_mul_le__c42634f13820
-- name    : P2M_GlobalTheory_BesselDecay_gN_mul_le__c42634f13820
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:19.895549+00:00
-- url     : https://prove2.me/theorems/e827fd7e-4c49-5091-8098-7acc5f541860
-- title:
--   P2 M Global Theory Bessel Decay g N mul le  c42634f13820: P2 M Global Theory Bessel Decay g N mul le  c42634f13820
-- statement:
--   The P2 M Global Theory Bessel Decay g N mul le  c42634f13820 construction uses the P2 M Global Theory Bessel Decay g N mul le  c42634f13820 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNonneg.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNonneg.lean#L12-L13

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselDecay

theorem P2M_GlobalTheory_BesselDecay_gN_mul_le__c42634f13820 {k r : ℕ} (a b : Mx k r) : B.gN (a * b) ≤ B.gN a * B.gN b := by sorry

alias «GlobalTheory».«BesselDecay».«gN_mul_le'» := P2M_GlobalTheory_BesselDecay_gN_mul_le__c42634f13820
