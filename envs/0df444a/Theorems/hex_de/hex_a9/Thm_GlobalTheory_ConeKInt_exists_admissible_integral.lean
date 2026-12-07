-- Prove2me | Theorems.hex_de.hex_a9.Thm_GlobalTheory_ConeKInt_exists_admissible_integral
-- name    : GlobalTheory.ConeKInt.exists_admissible_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:50.808546+00:00
-- url     : https://prove2.me/theorems/dea9b6c7-4e22-5c0e-846e-3dc8d6e2cbf3
-- title:
--   Cone KInt: exists admissible integral
-- statement:
--   The Cone KInt construction uses the exists admissible integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarEigen.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarEigen.lean#L32-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_0c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormConvergentThetaIntegral
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTripleStatement
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarEigen
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeKInt
open scoped Classical

theorem GlobalTheory.ConeKInt.exists_admissible_integral {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (t : Ω → ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) (ht : ∀ x, t x ∈ (adeleClass F).adm κ)
    (hint : ∀ Φ ∈ schA F κ, Integrable (fun x => t x Φ) μ) :
    ∃ l ∈ (adeleClass F).adm κ, ∀ Φ ∈ schA F κ, l Φ = ∫ x, t x Φ ∂μ := by sorry
