-- Prove2me | Theorems.hex_f5.hex_94.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_count_from_strict_anti
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.count_from_strict_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:09:12.155202+00:00
-- url     : https://prove2.me/theorems/f594ba23-77f1-593c-9637-1bd002bead3c
-- title:
--   T: count from strict anti
-- statement:
--   The T construction uses the count from strict anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L84-L96

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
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
open Formalism.InvariantFactorPaths

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.count_from_strict_anti (P : ℕ → Bool) (M : ℕ) {x x' : ℕ} (h : x < x') (hx : (1 ≤ x ∧ x ≤ M) ∧ P x = true) :
    countFrom P M x' < countFrom P M x := by sorry
