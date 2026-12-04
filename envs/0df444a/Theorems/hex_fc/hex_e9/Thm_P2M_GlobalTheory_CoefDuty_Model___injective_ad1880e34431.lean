-- Prove2me | Theorems.hex_fc.hex_e9.Thm_P2M_GlobalTheory_CoefDuty_Model___injective_ad1880e34431
-- name    : P2M_GlobalTheory_CoefDuty_Model___injective_ad1880e34431
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:57.500488+00:00
-- url     : https://prove2.me/theorems/fce92fe3-9bdf-5038-9721-e26234a6e37c
-- title:
--   P2 M Global Theory Coef Duty Model   injective ad1880e34431: P2 M Global Theory Coef Duty Model   injective ad1880e34431
-- statement:
--   The P2 M Global Theory Coef Duty Model   injective ad1880e34431 construction uses the P2 M Global Theory Coef Duty Model   injective ad1880e34431 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L61-L62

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}

theorem P2M_GlobalTheory_CoefDuty_Model___injective_ad1880e34431 (a : LocExt N₀ N₁ A₀ A₁ i₀ i₁) : Function.Injective a.φ := by sorry

alias «GlobalTheory».«CoefDuty».«Model».«φ_injective» := P2M_GlobalTheory_CoefDuty_Model___injective_ad1880e34431
