-- Prove2me | Theorems.hex_fd.hex_8b.Thm_GlobalTheory_NT_Model_heckeIdeal_prime
-- name    : GlobalTheory.NT.Model.heckeIdeal_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:34:23.031566+00:00
-- url     : https://prove2.me/theorems/fd8b05b8-8f95-563a-8f9c-51442ae8ae97
-- title:
--   Model: hecke Ideal prime
-- statement:
--   The Model construction uses the hecke Ideal prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L108-L117

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NT GlobalTheory.NT.Model
open NumberField IsDedekindDomain GlobalTheory.NT
open IsCyclotomicExtension.Rat
variable {K : Type} (L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.NT.Model.heckeIdeal_prime (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔮 : HeightOneSpectrum (𝓞 K)) :
    heckeIdeal L χ 𝔮.asIdeal = heckeVal L χ 𝔮 := by sorry
