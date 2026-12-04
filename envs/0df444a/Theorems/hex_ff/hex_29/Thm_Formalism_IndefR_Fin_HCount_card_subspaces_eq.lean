-- Prove2me | Theorems.hex_ff.hex_29.Thm_Formalism_IndefR_Fin_HCount_card_subspaces_eq
-- name    : Formalism.IndefR.Fin.HCount.card_subspaces_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:42.50415+00:00
-- url     : https://prove2.me/theorems/ff2968c9-f774-5a35-9948-b0d964620199
-- title:
--   HCount: card subspaces eq
-- statement:
--   The HCount construction uses the card subspaces eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L610-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L610-L633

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

theorem Formalism.IndefR.Fin.HCount.card_subspaces_eq {K : Type} [Field K] [Fintype K] {n k : ℕ} (hk : k ≤ n) :
    Nat.card {U : Submodule K (Fin n → K) // finrank K U = n - k ∧ True} = Formalism.G0.gaussBinom (Fintype.card K) n k := by sorry
