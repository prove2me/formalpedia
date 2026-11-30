-- Prove2me | Theorems.hex_fa.hex_17.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restCount_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restCount_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:01.687908+00:00
-- url     : https://prove2.me/theorems/fa17c38f-a36f-5d7d-b4f8-bda6a4b65431
-- title:
--   Pf: rest Count of
-- statement:
--   The Pf construction uses the rest Count of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/RestCountOf.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/RestCountOf.lean#L113-L125

import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
import Definitions.hex_56.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestCountOf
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.restCount_of (C₀ Crk : ℝ) (hL : RestLam C₀) (hS : RestSeg C₀) (hP : RestPad C₀) (hSum : RestSum C₀ Crk) :
    RestCount C₀ Crk := by sorry
