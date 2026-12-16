-- Prove2me | Theorems.hex_e5.hex_93.Thm_GlobalTheory_ThK_LemF_ConePass_linear_iterated_integral
-- name    : GlobalTheory.ThK.LemF.ConePass.linear_iterated_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:46:04.158106+00:00
-- url     : https://prove2.me/theorems/e593a9da-bef9-5e77-9052-7a9f962fd8b5
-- title:
--   Cone Pass: linear iterated integral
-- statement:
--   The Cone Pass construction uses the linear iterated integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLocalPartCaseB.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLocalPartCaseB.lean#L12-L36

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_1f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseB
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.ConePass

theorem GlobalTheory.ThK.LemF.ConePass.linear_iterated_integral {α β Y : Type} [MeasurableSpace α] [MeasurableSpace β] (μK : Measure α) (μ : Measure β)
    {N : ℕ} (f : Fin N → Y → ℂ) (c : Fin N → α → β → ℂ) (h1 : ∀ i k, Integrable (c i k) μ)
    (h2 : ∀ i, Integrable (fun k => ∫ t, c i k t ∂μ) μK) (g : α → β → Y → ℂ)
    (hg : ∀ k t y, g k t y = ∑ i, c i k t * f i y) (l : (Y → ℂ) →ₗ[ℂ] ℂ) :
    l (fun y => ∫ k, ∫ t, g k t y ∂μ ∂μK) = ∫ k, ∫ t, l (g k t) ∂μ ∂μK := by sorry
