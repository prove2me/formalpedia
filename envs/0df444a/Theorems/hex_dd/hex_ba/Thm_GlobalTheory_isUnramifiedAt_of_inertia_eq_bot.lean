-- Prove2me | Theorems.hex_dd.hex_ba.Thm_GlobalTheory_isUnramifiedAt_of_inertia_eq_bot
-- name    : GlobalTheory.isUnramifiedAt_of_inertia_eq_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:16:03.876459+00:00
-- url     : https://prove2.me/theorems/ddbabc52-413a-55a1-82e8-c37cd7957ed5
-- title:
--   Global Theory: is Unramified At of inertia eq bot
-- statement:
--   The Global Theory construction uses the is Unramified At of inertia eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnramifiedAtOfInertiaEqBot.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnramifiedAtOfInertiaEqBot.lean#L8-L16

import Mathlib
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_7d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnramifiedAtOfInertiaEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.isUnramifiedAt_of_inertia_eq_bot (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (P : Ideal (𝓞 M)) [P.IsPrime] (hP : P ≠ ⊥)
    (h : P.inertia (M ≃ₐ[K] M) = ⊥) : Algebra.IsUnramifiedAt (𝓞 K) P := by sorry
