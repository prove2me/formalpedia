-- Prove2me | Theorems.hex_f5.hex_e5.Thm_Formalism_IndefR_Fock_Skew_integral_translate
-- name    : Formalism.IndefR.Fock.Skew.integral_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:39.26541+00:00
-- url     : https://prove2.me/theorems/f5e51db8-a835-54bf-a69b-e53262812528
-- title:
--   Skew: integral translate
-- statement:
--   The Skew construction uses the integral translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L42-L67

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.Skew.integral_translate {S T : HSp D} (μ : Measure (WO S T)) (𝓕 : Set (WO S T)) [μ.IsAddHaarMeasure]
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) (F : WO S T → ℂ)
    (hinv : ∀ (γ : ratL T S) w, F (γ +ᵥ w) = F w) (v : WO S T) :
    ∫ w in 𝓕, F (v + w) ∂μ = ∫ w in 𝓕, F w ∂μ := by sorry
