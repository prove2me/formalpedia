-- Prove2me | Theorems.hex_fe.hex_14.Thm_P2M_UpperTheory_Reformulated_B_Qi33_aux3__56cd36b44836
-- name    : P2M_UpperTheory_Reformulated_B_Qi33_aux3__56cd36b44836
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:35.680049+00:00
-- url     : https://prove2.me/theorems/fe1435b9-7260-57a5-af38-d5fd60d9edf2
-- title:
--   P2 M Upper Theory Reformulated B Qi33 aux3  56cd36b44836: P2 M Upper Theory Reformulated B Qi33 aux3  56cd36b44836
-- statement:
--   The P2 M Upper Theory Reformulated B Qi33 aux3  56cd36b44836 construction uses the P2 M Upper Theory Reformulated B Qi33 aux3  56cd36b44836 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsBasisOfPid.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsBasisOfPid.lean#L24-L32

import Mathlib
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qi33_aux3__56cd36b44836.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) (r : R) {x : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → r • x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by sorry

alias «UpperTheory».«Reformulated».«B».«Qi33».«aux3».«» := P2M_UpperTheory_Reformulated_B_Qi33_aux3__56cd36b44836
