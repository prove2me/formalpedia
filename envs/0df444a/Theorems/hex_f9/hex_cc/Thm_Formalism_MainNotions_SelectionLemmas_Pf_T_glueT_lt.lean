-- Prove2me | Theorems.hex_f9.hex_cc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_glueT_lt
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.glueT_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:57.495446+00:00
-- url     : https://prove2.me/theorems/f9ccf2fd-cbea-58b4-a953-64941e957be9
-- title:
--   T: glue T lt
-- statement:
--   The T construction uses the glue T lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DomOfStripDown.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DomOfStripDown.lean#L11-L13

import Definitions.hex_3f.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TailTGlueT
import Definitions.hex_07.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DomOfStripDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.glueT_lt (t : ℕ) (be : ℤ) (τ : Fin (K + t) → ℤ) (m : Fin (r + K)) (h : m.val < r - t) :
    glueT t be τ m = be := by sorry
