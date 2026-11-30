-- Prove2me | Theorems.hex_ef.hex_7a.Thm_UpperTheory_Reformulated_B_PlacewiseToOutsideS_wd_wd
-- name    : UpperTheory.Reformulated.B.PlacewiseToOutsideS.wd_wd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:35.15426+00:00
-- url     : https://prove2.me/theorems/ef7adeda-04a8-47c4-89d1-c3e8af2aa7ea
-- title:
--   Placewise To Outside S: wd wd
-- statement:
--   The Placewise To Outside S construction uses the wd wd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PlacewiseToOutsideS.lean#L51-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PlacewiseToOutsideS.lean#L51-L88

import Mathlib
import Definitions.hex_56.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PlacewiseToOutsideS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.PlacewiseToOutsideS.wd_wd :
    ∀ {σ E : Type} [inst : LinearOrder σ] [inst_1 : AddCommGroup E] [inst_2 : _root_.Module ℂ E] (w : σ → Module.End ℂ E),
      (∀ (i j : σ), Commute (w i) (w j)) →
        ∀ (c : Finset σ → E),
          (UpperTheory.Reformulated.B.PlacewiseToOutsideS.wd w : (Finset σ → E) → Finset σ → E) ((UpperTheory.Reformulated.B.PlacewiseToOutsideS.wd w : (Finset σ → E) → Finset σ → E) c) =
            (0 : Finset σ → E) := by sorry
