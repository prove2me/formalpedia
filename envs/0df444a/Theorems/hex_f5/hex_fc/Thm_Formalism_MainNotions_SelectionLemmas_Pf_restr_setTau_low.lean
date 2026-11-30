-- Prove2me | Theorems.hex_f5.hex_fc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restr_setTau_low
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restr_setTau_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:11.986254+00:00
-- url     : https://prove2.me/theorems/f5fc71bb-7bc6-5b10-857c-50955bf733eb
-- title:
--   Pf: restr set Tau low
-- statement:
--   The Pf construction uses the restr set Tau low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TauDegreeOnPathBound.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TauDegreeOnPathBound.lean#L64-L68

import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ) [NeZero K]

theorem Formalism.MainNotions.SelectionLemmas.Pf.restr_setTau_low (j : ℤ) (b : ℤ → ℕ) (e : Fin r → ℕ) (x : ℤ) (hx : x < X.F.fr j 0) :
    X.restr j b x = X.restr j (X.setTau j b e) x := by sorry
