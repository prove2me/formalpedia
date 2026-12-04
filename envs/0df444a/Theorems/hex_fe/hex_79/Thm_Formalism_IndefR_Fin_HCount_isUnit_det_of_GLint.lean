-- Prove2me | Theorems.hex_fe.hex_79.Thm_Formalism_IndefR_Fin_HCount_isUnit_det_of_GLint
-- name    : Formalism.IndefR.Fin.HCount.isUnit_det_of_GLint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:01.568305+00:00
-- url     : https://prove2.me/theorems/fe797461-6dd6-5e58-8ba2-5f9e1ddf0d67
-- title:
--   HCount: is Unit det of GLint
-- statement:
--   The HCount construction uses the is Unit det of GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L390-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L390-L396

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]

theorem Formalism.IndefR.Fin.HCount.isUnit_det_of_GLint {n : Type} [Fintype n] [DecidableEq n] {k : GL n L} (hk : k ∈ Formalism.UG.GLint n O) :
    ∃ u : O, IsUnit u ∧ (k : Matrix n n L).det = u := by sorry
