-- Prove2me | Theorems.hex_e7.hex_b0.Thm_Formalism_IndefR_Fin_HCount_exists_linearEquiv_map
-- name    : Formalism.IndefR.Fin.HCount.exists_linearEquiv_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:49.861554+00:00
-- url     : https://prove2.me/theorems/e7b0b2ad-4087-5b96-b4a7-073fd096a9c9
-- title:
--   HCount: exists linear Equiv map
-- statement:
--   The HCount construction uses the exists linear Equiv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L414-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L414-L434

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

theorem Formalism.IndefR.Fin.HCount.exists_linearEquiv_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W U : Submodule K V) (h : finrank K W = finrank K U) : ∃ φ : V ≃ₗ[K] V, W.map (φ : V →ₗ[K] V) = U := by sorry
