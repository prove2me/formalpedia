-- Prove2me | Theorems.hex_f0.hex_2d.Thm_BaseChangeColon_Corr_mono
-- name    : BaseChangeColon.Corr.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:24:42.481403+00:00
-- url     : https://prove2.me/theorems/f02db3d2-c79b-4e82-82f4-82d0c949f89c
-- title:
--   Corr: mono
-- statement:
--   The Corr construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean#L67-L77

import Mathlib
import Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.Corr
variable {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {P' : Ideal R'} {s : R}

theorem BaseChangeColon.Corr.mono (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') {Q W : Ideal R'} (hW : W.IsPrime)
    (hPQ : P' ≤ Q) (hPW : P' ≤ W) (hs : φ s ∉ W) (hle : Q.comap φ ≤ W.comap φ) : Q ≤ W := by sorry
