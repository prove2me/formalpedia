-- Prove2me | Theorems.hex_fc.hex_b9.Thm_Formalism_MainNotions_Gaps_LevGap_LbOf_eq_latT
-- name    : Formalism.MainNotions.Gaps.LevGap.LbOf_eq_latT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:41:00.438147+00:00
-- url     : https://prove2.me/theorems/fcb91635-05c4-5d7d-ad8a-2fdc83e20803
-- title:
--   Lev Gap: Lb Of eq lat T
-- statement:
--   The Lev Gap construction uses the Lb Of eq lat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L288-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L288-L298

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.MainNotions.Gaps.LevGap.LbOf_eq_latT {k : ℕ} (hk : 0 < k) (pz : 𝓞 E) : LbOf k pz = latT (⟨0, hk⟩ : Fin k) pz := by sorry
