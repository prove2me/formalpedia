-- Prove2me | Theorems.hex_dc.hex_ff.Thm_GlobalTheory_RayZeta_isRayFun_rayIndicator
-- name    : GlobalTheory.RayZeta.isRayFun_rayIndicator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:39:42.853975+00:00
-- url     : https://prove2.me/theorems/dcff9fe1-9abf-5531-b5a1-538d80db2196
-- title:
--   Ray Zeta: is Ray Fun ray Indicator
-- statement:
--   The Ray Zeta construction uses the is Ray Fun ray Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L131-L134

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.RayZeta
variable {K : Type} [Field K] [NumberField K] {𝔣 : Ideal (𝓞 K)}

theorem GlobalTheory.RayZeta.isRayFun_rayIndicator (𝔞 : Ideal (𝓞 K)) : IsRayFun 𝔣 (rayIndicator 𝔣 𝔞) := by sorry
