-- Prove2me | Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_exists_poly_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.exists_poly_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:29.772757+00:00
-- url     : https://prove2.me/theorems/dc7678de-0948-583a-a13c-cc3a7c95753e
-- title:
--   Quot Model: exists poly zero
-- statement:
--   The Quot Model construction uses the exists poly zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L233-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L233-L241

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.exists_poly_zero {t a : Ω} (ha : a ∈ chartRing o (mseg (pt t)) (fun _ => 0)) :
    ∃ P : Polynomial o, Polynomial.aeval t P = a := by sorry
