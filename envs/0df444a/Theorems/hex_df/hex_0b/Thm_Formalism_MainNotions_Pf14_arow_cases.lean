-- Prove2me | Theorems.hex_df.hex_0b.Thm_Formalism_MainNotions_Pf14_arow_cases
-- name    : Formalism.MainNotions.Pf14.arow_cases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:04.265675+00:00
-- url     : https://prove2.me/theorems/df0b6783-448b-5f9d-a544-e2f472dc15b7
-- title:
--   Pf14: arow cases
-- statement:
--   The Pf14 construction uses the arow cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean#L142-L153

import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Pf14.arow_cases (F : Frames n' r) (s : ℤ) (l : ℕ) :
    Arow F s l = s ∨ (Arow F s l < s ∧ posOf n' (Arow F s l) ∈ F.TT) := by sorry
