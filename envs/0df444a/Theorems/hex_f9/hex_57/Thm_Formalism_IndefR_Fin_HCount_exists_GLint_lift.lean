-- Prove2me | Theorems.hex_f9.hex_57.Thm_Formalism_IndefR_Fin_HCount_exists_GLint_lift
-- name    : Formalism.IndefR.Fin.HCount.exists_GLint_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:42.753707+00:00
-- url     : https://prove2.me/theorems/f9570c05-737a-5f99-a9ce-7f85bab1a804
-- title:
--   HCount: exists GLint lift
-- statement:
--   The HCount construction uses the exists GLint lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L96-L108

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

theorem Formalism.IndefR.Fin.HCount.exists_GLint_lift {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n (IsLocalRing.ResidueField O))
    (hP : P.det ≠ 0) : ∃ g : GL n L, g ∈ Formalism.UG.GLint n O ∧ redM O (g : Matrix n n L) = P := by sorry
