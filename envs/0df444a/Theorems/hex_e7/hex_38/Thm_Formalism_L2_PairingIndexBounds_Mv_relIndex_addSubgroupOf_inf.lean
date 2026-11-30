-- Prove2me | Theorems.hex_e7.hex_38.Thm_Formalism_L2_PairingIndexBounds_Mv_relIndex_addSubgroupOf_inf
-- name    : Formalism.L2.PairingIndexBounds.Mv.relIndex_addSubgroupOf_inf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:55.970902+00:00
-- url     : https://prove2.me/theorems/e73893db-1f5d-599f-90b6-e309bea4d5c5
-- title:
--   Mv: rel Index add Subgroup Of inf
-- statement:
--   The Mv construction uses the rel Index add Subgroup Of inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L78-L85

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Mv.relIndex_addSubgroupOf_inf (X Y Z : AddSubgroup V) :
    (X.addSubgroupOf Z).relIndex (Y.addSubgroupOf Z) = (X ⊓ Z).relIndex (Y ⊓ Z) := by sorry
