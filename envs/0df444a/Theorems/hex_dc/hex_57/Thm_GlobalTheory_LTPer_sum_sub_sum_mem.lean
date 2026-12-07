-- Prove2me | Theorems.hex_dc.hex_57.Thm_GlobalTheory_LTPer_sum_sub_sum_mem
-- name    : GlobalTheory.LTPer.sum_sub_sum_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:24:34.456746+00:00
-- url     : https://prove2.me/theorems/dc57aff3-8b7a-5bdc-b34f-2b9738d2e81c
-- title:
--   LTPer: sum sub sum mem
-- statement:
--   The LTPer construction uses the sum sub sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LtSeriesCoeffEqZero.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LtSeriesCoeffEqZero.lean#L15-L24

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansionStatement
import Definitions.hex_8c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernelStatement
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZeroStatement
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.LTPer

theorem GlobalTheory.LTPer.sum_sub_sum_mem {A : Type*} [CommRing A] (I : Ideal A) {x : A} (hx : x ∈ I) (c : ℕ → A) (N : ℕ)
    (hc : ∀ j, N ≤ j → c j = 0) (n : ℕ) :
    ∑ j ∈ Finset.range N, c j * x ^ j - ∑ j ∈ Finset.range n, c j * x ^ j ∈ I ^ n := by sorry
