-- Prove2me | Theorems.hex_e5.hex_3b.Thm_GlobalTheory_KSp_Cancel_mul_mem_cball_iff
-- name    : GlobalTheory.KSp.Cancel.mul_mem_cball_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:40.272722+00:00
-- url     : https://prove2.me/theorems/e53b25a9-4e7e-5c13-9aa9-443386cd6a64
-- title:
--   Cancel: mul mem cball iff
-- statement:
--   The Cancel construction uses the mul mem cball iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralNormFormNonNormCancel.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralNormFormNonNormCancel.lean#L39-L42

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_42.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenNormClosedBallQuadraticStatement
import Definitions.hex_8a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralClosedBallAddCharEqZeroStatement
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMeasureEqSmulAddHaarLocalFieldStatement
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNormStatement
import Definitions.hex_e0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulLeftEqNormSmulStatement
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadExtTopologyStatement
import Definitions.hex_57.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormNonNormCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
open GlobalTheory GlobalTheory.KSp GlobalTheory.KSp.Cancel
open ValuativeRel
open scoped Topology NNReal

theorem GlobalTheory.KSp.Cancel.mul_mem_cball_iff {F : Type} [Field F] [ValuativeRel F] (a s : Fˣ) (x : F) :
    valuation F ((a : F) * x) ≤ valuation F (s : F) ↔ valuation F x ≤ valuation F ((a⁻¹ * s : Fˣ) : F) := by sorry
