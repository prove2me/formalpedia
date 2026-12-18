-- Prove2me | Theorems.hex_f2.hex_6c.Thm_GlobalTheory_ZEul_partVec_injective
-- name    : GlobalTheory.ZEul.partVec_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:42:46.014709+00:00
-- url     : https://prove2.me/theorems/f26cea04-2721-5c65-bfa5-a847e3ae39f8
-- title:
--   ZEul: part Vec injective
-- statement:
--   The ZEul construction uses the part Vec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumRankinSelbergSchurTermFinsuppEulerProduct.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumRankinSelbergSchurTermFinsuppEulerProduct.lean#L18-L22

import Mathlib
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_83.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRankinSelbergSchurTermFinsuppEulerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.ZEul
open GlobalTheory.JSW

theorem GlobalTheory.ZEul.partVec_injective {n : ℕ} : Function.Injective (partVec (n := n)) := by sorry
