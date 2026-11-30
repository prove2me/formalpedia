-- Prove2me | Theorems.hex_fb.hex_33.Thm_KStar_IdealValuations_count_fromBase
-- name    : KStar.IdealValuations.count_fromBase
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:32:58.426487+00:00
-- url     : https://prove2.me/theorems/fb3356ba-c4f0-5cc8-9121-c77f07fc9527
-- title:
--   Ideal Valuations: count from Base
-- statement:
--   The Ideal Valuations construction uses the count from Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ConjCount.lean#L64-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/ConjCount.lean#L64-L98

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Mathlib
import Definitions.hex_bf.hex_9c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ConjCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

theorem KStar.IdealValuations.count_fromBase (v : HeightOneSpectrum (𝓞 K)) {b : IdealGroup K} (hb : b ∈ fromBase K) :
    FractionalIdeal.count K v (b : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K (conjPrime v) (b : FractionalIdeal (𝓞 K)⁰ K) := by sorry
