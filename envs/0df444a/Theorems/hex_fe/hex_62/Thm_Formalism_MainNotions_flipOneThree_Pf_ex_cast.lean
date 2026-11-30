-- Prove2me | Theorems.hex_fe.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_ex_cast
-- name    : Formalism.MainNotions.flipOneThree.Pf.ex_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:19.032599+00:00
-- url     : https://prove2.me/theorems/fe62cd99-14c3-59e1-9049-d3c3ce8a9290
-- title:
--   Pf: ex cast
-- statement:
--   The Pf construction uses the ex cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SegStartSpec.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SegStartSpec.lean#L50-L57

import Definitions.hex_a4.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula
import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.ex_cast {n' : ℕ} {TT : Finset (Fin n')} (z : Fin n' → ℤ) (c : ℕ) (s : Fin n') (hs : s ∈ TT) (h0 : 0 ≤ z s) :
    ((ex (TT := TT) (fun s => (z s + c).toNat) s : ℕ) : ℝ) = (z s : ℝ) + c := by sorry
