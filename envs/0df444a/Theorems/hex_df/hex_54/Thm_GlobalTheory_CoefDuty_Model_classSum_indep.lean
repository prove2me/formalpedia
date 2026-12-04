-- Prove2me | Theorems.hex_df.hex_54.Thm_GlobalTheory_CoefDuty_Model_classSum_indep
-- name    : GlobalTheory.CoefDuty.Model.classSum_indep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:53.754812+00:00
-- url     : https://prove2.me/theorems/df545afd-edc0-5059-a04a-efa5c9241748
-- title:
--   Model: class Sum indep
-- statement:
--   The Model construction uses the class Sum indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L176-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L176-L205

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.CoefDuty.Model.classSum_indep (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ) (hβ : IsInvForm a β) (J : Subgroup (GAf L n))
    (χ : J →* ℂˣ) (hχ : ∀ κ, starRingEnd ℂ (χ κ : ℂ) * (χ κ : ℂ) = 1) (T T' : Finset (GAf L n))
    (hT : IsClassReps J T) (hT' : IsClassReps J T') (f f' : GAf L n → a.W) (hf : f ∈ NG.TypeSp a.ρ J χ)
    (hf' : f' ∈ NG.TypeSp a.ρ J χ) : classSum a β J T f f' = classSum a β J T' f f' := by sorry
