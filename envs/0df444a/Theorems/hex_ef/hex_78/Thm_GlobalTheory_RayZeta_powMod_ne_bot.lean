-- Prove2me | Theorems.hex_ef.hex_78.Thm_GlobalTheory_RayZeta_powMod_ne_bot
-- name    : GlobalTheory.RayZeta.powMod_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:43.718964+00:00
-- url     : https://prove2.me/theorems/ef785e94-1c75-5f39-ad7f-b0a1b3b1aaf5
-- title:
--   Ray Zeta: pow Mod ne bot
-- statement:
--   The Ray Zeta construction uses the pow Mod ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelKlingenDeligneRibet.lean#L95-L96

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

theorem GlobalTheory.RayZeta.powMod_ne_bot {l : ℕ} (hl : l ≠ 0) (n : ℕ) : powMod K l n ≠ ⊥ := by sorry
