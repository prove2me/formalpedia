-- Prove2me | Theorems.hex_dc.hex_0c.Thm_GlobalTheory_ConeExch_admissible_integral_exchange
-- name    : GlobalTheory.ConeExch.admissible_integral_exchange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:22:45.607809+00:00
-- url     : https://prove2.me/theorems/dc0c7e40-6b66-5052-91f7-ef9b66aa38ec
-- title:
--   Cone Exch: admissible integral exchange
-- statement:
--   The Cone Exch construction uses the admissible integral exchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralConverges.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralConverges.lean#L23-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleTop
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerVanishingStatement
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParts
import Definitions.hex_62.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralConverges
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open GlobalTheory GlobalTheory.ConeExch
open scoped Classical

theorem GlobalTheory.ConeExch.admissible_integral_exchange {F : Type} [Field F] [NumberField F] {κ T : Type} [Fintype κ] [MeasurableSpace T] (μ : Measure T) {m : ℕ}
    (φ : Fin m → (κ → Af F) → ℂ) (hφ : ∀ j, φ j ∈ SB _) (f : Fin m → T → SInf F κ)
    (hm : ∀ j y, AEStronglyMeasurable (fun t => f j t y) μ)
    (hb : ∀ j k n, ∃ b : T → ℝ, Integrable b μ ∧ ∀ t, SchwartzMap.seminorm ℂ k n (f j t) ≤ b t)
    (D : T → (κ → AF F) → ℂ) (hD : ∀ t, D t = ∑ j, pureA F (f j t) (φ j)) :
    (fun y => ∫ t, D t y ∂μ) ∈ schA F κ ∧ ∀ l ∈ (adeleClass F).adm κ,
      Integrable (fun t => l (D t)) μ ∧ l (fun y => ∫ t, D t y ∂μ) = ∫ t, l (D t) ∂μ := by sorry
