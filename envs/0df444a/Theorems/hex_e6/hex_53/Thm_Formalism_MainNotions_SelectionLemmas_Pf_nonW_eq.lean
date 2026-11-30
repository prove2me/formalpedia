-- Prove2me | Theorems.hex_e6.hex_53.Thm_Formalism_MainNotions_SelectionLemmas_Pf_nonW_eq
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.nonW_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:51.528054+00:00
-- url     : https://prove2.me/theorems/e653165d-a73a-556f-8e8a-48f0bc65d8f6
-- title:
--   Pf: non W eq
-- statement:
--   The Pf construction uses the non W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L209-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L209-L220

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
open Classical

theorem Formalism.MainNotions.SelectionLemmas.Pf.nonW_eq [NeZero r] (hV : F.Valid L₁ N₁) (j : ℤ) :
    nonW F j = (Finset.Ioc (eFr F (j - 1)) (eFr F j)).filter fun x => posOf n' x ∈ F.TT := by sorry
