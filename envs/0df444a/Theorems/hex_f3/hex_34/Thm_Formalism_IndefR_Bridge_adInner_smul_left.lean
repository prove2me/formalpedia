-- Prove2me | Theorems.hex_f3.hex_34.Thm_Formalism_IndefR_Bridge_adInner_smul_left
-- name    : Formalism.IndefR.Bridge.adInner_smul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:41.821784+00:00
-- url     : https://prove2.me/theorems/f334090d-7ac2-59fd-8c05-247271837cfb
-- title:
--   Bridge: ad Inner smul left
-- statement:
--   The Bridge construction uses the ad Inner smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L449-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L449-L452

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}

theorem Formalism.IndefR.Bridge.adInner_smul_left (s : ℂ) (F F' : G → W) :
    adInner ι J y (s • F) F' = starRingEnd ℂ s * adInner ι J y F F' := by sorry
