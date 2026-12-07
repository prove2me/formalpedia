-- Prove2me | Theorems.hex_e5.hex_66.Thm_GlobalTheory_ConeSliceWeak_tendsto_family_zero
-- name    : GlobalTheory.ConeSliceWeak.tendsto_family_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:59.126264+00:00
-- url     : https://prove2.me/theorems/e56627df-7cde-53fd-814c-909981cb5107
-- title:
--   Cone Slice Weak: tendsto family zero
-- statement:
--   The Cone Slice Weak construction uses the tendsto family zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLevelMeasure.lean#L80-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarLevelMeasure.lean#L80-L127

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLevelMeasure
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceWeak
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ConeSliceWeak.tendsto_family_zero {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {K : Type} [TopologicalSpace K]
    [WeaklyLocallyCompactSpace K] (l : K → ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) (hl : ∀ k, l k ∈ (adeleClass F).adm κ)
    (hc : ∀ Φ ∈ schA F κ, Continuous fun k => l k Φ) (k₀ : K) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    Tendsto (fun p : K × ((κ → AF F) × (κ → AF F)) => l p.1 (schrLin ψ p.2 Φ)) (𝓝 (k₀, 0)) (𝓝 (l k₀ Φ)) := by sorry
