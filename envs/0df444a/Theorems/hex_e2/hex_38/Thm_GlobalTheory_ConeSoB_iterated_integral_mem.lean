-- Prove2me | Theorems.hex_e2.hex_38.Thm_GlobalTheory_ConeSoB_iterated_integral_mem
-- name    : GlobalTheory.ConeSoB.iterated_integral_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:31:32.16946+00:00
-- url     : https://prove2.me/theorems/e2381b52-b876-5868-b413-7bd411fe4fee
-- title:
--   Cone So B: iterated integral mem
-- statement:
--   The Cone So B construction uses the iterated integral mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerThetaEval.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerThetaEval.lean#L14-L30

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_cb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerThetaEval
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB

theorem GlobalTheory.ConeSoB.iterated_integral_mem {α β Y : Type} [MeasurableSpace α] [MeasurableSpace β] (μK : Measure α) (μ : Measure β)
    (S : Submodule ℂ (Y → ℂ)) {N : ℕ} (f : Fin N → Y → ℂ) (c : Fin N → α → β → ℂ) (hf : ∀ i, f i ∈ S)
    (hc1 : ∀ i k, Integrable (c i k) μ) (hc2 : ∀ i, Integrable (fun k => ∫ l, c i k l ∂μ) μK)
    (g : α → β → Y → ℂ) (hsum : ∀ k l y, g k l y = ∑ i, c i k l * f i y) :
    (fun y => ∫ k, ∫ l, g k l y ∂μ ∂μK) ∈ S := by sorry
