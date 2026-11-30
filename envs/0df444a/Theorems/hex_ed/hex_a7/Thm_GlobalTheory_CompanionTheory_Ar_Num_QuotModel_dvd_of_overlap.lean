-- Prove2me | Theorems.hex_ed.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_dvd_of_overlap
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.dvd_of_overlap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:46:57.60571+00:00
-- url     : https://prove2.me/theorems/eda7e2ff-b337-51bf-a4d5-3f65b06ba639
-- title:
--   Quot Model: dvd of overlap
-- statement:
--   The Quot Model construction uses the dvd of overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L254-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L254-L278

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
open Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.dvd_of_overlap {t : Ω} (ht0 : t ≠ 0) (ht : Function.Injective (aeval (R := o) t)) (ϖ : o)
    (G D Z : o[X]) (m : ℕ)
    (h : t ^ m * aeval t⁻¹ G = aeval t D * (t ^ m * t) + algebraMap o Ω ϖ * aeval t Z) :
    C ϖ ∣ G := by sorry
