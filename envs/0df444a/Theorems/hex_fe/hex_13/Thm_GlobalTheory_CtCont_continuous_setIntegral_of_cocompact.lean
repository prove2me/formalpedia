-- Prove2me | Theorems.hex_fe.hex_13.Thm_GlobalTheory_CtCont_continuous_setIntegral_of_cocompact
-- name    : GlobalTheory.CtCont.continuous_setIntegral_of_cocompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:43:51.602485+00:00
-- url     : https://prove2.me/theorems/fe13a0c5-e6c6-57a4-b072-476fb7f1bb66
-- title:
--   Ct Cont: continuous set Integral of cocompact
-- statement:
--   The Ct Cont construction uses the continuous set Integral of cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermUnipotentIntegralBound.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermUnipotentIntegralBound.lean#L14-L37

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmeticStatement
import Definitions.hex_c4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory GlobalTheory.CtCont

theorem GlobalTheory.CtCont.continuous_setIntegral_of_cocompact {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [FirstCountableTopology G] (Γ N : Subgroup G) [MeasurableSpace N] [OpensMeasurableSpace N]
    (hc : GlobalTheory.Cusp.Cocompact Γ N) (f : G → ℂ) (hf : Continuous f) (hinv : ∀ γ ∈ Γ, ∀ h, f (γ * h) = f h)
    (μ : Measure N) (𝓕 : Set N) (h𝓕 : μ 𝓕 ≠ ⊤) :
    Continuous (fun g => ∫ u in 𝓕, f (u.1 * g) ∂μ) := by sorry
