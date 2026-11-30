-- Prove2me | Theorems.hex_ee.hex_16.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLam_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restLam_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:09.223759+00:00
-- url     : https://prove2.me/theorems/ee160cd0-2549-5fd9-ba1e-c885296edce5
-- title:
--   Pf: rest Lam of
-- statement:
--   The Pf construction uses the rest Lam of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/RestLamOf.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/RestLamOf.lean#L7-L8

import Definitions.hex_49.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.restLam_of (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (C₀ : ℝ) (hDeg : RestLamDeg C₀) : RestLam C₀ := by sorry
