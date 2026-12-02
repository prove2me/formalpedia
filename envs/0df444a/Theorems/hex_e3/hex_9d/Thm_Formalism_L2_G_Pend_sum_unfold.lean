-- Prove2me | Theorems.hex_e3.hex_9d.Thm_Formalism_L2_G_Pend_sum_unfold
-- name    : Formalism.L2.G.Pend.sum_unfold
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:21:44.192639+00:00
-- url     : https://prove2.me/theorems/e39d28a2-fec4-5a11-a9c5-232dc84cf25c
-- title:
--   Pend: sum unfold
-- statement:
--   The Pend construction uses the sum unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L91-L99

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
variable {Γ A K : Type} [Group Γ] [Field K] [CharZero K] (sm : Γ → A → A)
  (h1 : ∀ a, sm 1 a = a) (hm : ∀ γ γ' a, sm (γ * γ') a = sm γ (sm γ' a))
include h1 hm

theorem Formalism.L2.G.Pend.sum_unfold (S : A → Prop) (Rp : Finset A) (hRp : ∀ a ∈ Rp, S a)
    (hex : ∀ a, S a → ∃! a0, a0 ∈ Rp ∧ ∃ γ, a = sm γ a0)
    (hst : ∀ a, S a → 0 < Nat.card {γ : Γ // sm γ a = a}) (B : Finset A) (hB : ∀ b ∈ B, S b) (f : A → K) :
    ∑ b ∈ B, f b = ∑ b0 ∈ Rp.attach, (Nat.card {γ : Γ // sm γ b0.1 = b0.1} : K)⁻¹ *
      ∑ γ ∈ TT sm h1 hm b0.1 (Nat.card_pos_iff.1 (hst b0.1 (hRp b0.1 b0.2))).2 B, f (sm γ b0.1) := by sorry
